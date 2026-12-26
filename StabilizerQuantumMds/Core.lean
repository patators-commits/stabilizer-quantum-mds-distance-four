module

public import StabilizerQuantumMds.Defs
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace QuantumMDS

namespace Stage3Shunt

open Finset

noncomputable section

def pulse (p : ℕ) (x : ZMod p) : ℤ :=
  (if x = 0 then (p : ℤ) else 0) - 1

lemma pulse_sum {p : ℕ} [Fact p.Prime]
    {G H : Type} [Fintype G] [Fintype H] [AddCommGroup H]
    (b : G → H → ZMod p)
    (hb : ∀ x y z, b x (y + z) = b x y + b x z)
    (L : Finset G) (hL : ∀ x, x ∈ L ↔ ∀ y, b x y = 0) :
    (∑ x, ∑ y, pulse p (b x y)) =
      (L.card : ℤ) * ((Fintype.card H : ℤ) * ((p : ℤ) - 1)) := by
  classical
  calc
    _ = ∑ x : G, if x ∈ L then
          (Fintype.card H : ℤ) * ((p : ℤ) - 1) else 0 := by
      refine sum_congr rfl ?_
      intro x _
      split
      · next hx =>
        calc
          _ = ∑ _y : H, ((p : ℤ) - 1) := by
            refine sum_congr rfl ?_
            intro y _
            rw [(hL x).mp hx y, pulse, if_pos rfl]
          _ = _ := by
            rw [sum_const, card_univ, nsmul_eq_mul]
      · next hx =>
        obtain ⟨a, ha⟩ := not_forall.mp (mt (hL x).mpr hx)
        let f : H →+ ZMod p :=
          { toFun := b x
            map_zero' := by simpa using (hb x 0 0).symm
            map_add' := hb x }
        have sur : ∀ t : ZMod p, ∃ z : H, b x z = t := by
          intro t
          refine ⟨(t / b x a).val • a, ?_⟩
          change f ((t / b x a).val • a) = t
          rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
          exact div_mul_cancel₀ _ ha
        have hz : ∑ t : ZMod p, pulse p t = 0 := by
          simp [pulse, sum_sub_distrib, ZMod.card]
        have he : (p : ℤ) * (∑ y : H, pulse p (b x y)) = 0 := by
          calc
            _ = ∑ _t : ZMod p, ∑ y : H, pulse p (b x y) := by
              simp [ZMod.card]
            _ = ∑ t : ZMod p, ∑ y : H, pulse p (b x y + t) := by
              refine sum_congr rfl ?_
              intro t _
              obtain ⟨z, rfl⟩ := sur t
              simp_rw [← hb]
              exact (Equiv.sum_comp (Equiv.addRight z)
                (fun y => pulse p (b x y))).symm
            _ = 0 := by
              rw [sum_comm]
              refine sum_eq_zero ?_
              intro y _
              exact (Equiv.sum_comp (Equiv.addLeft (b x y)) (pulse p)).trans hz
        exact (mul_eq_zero.mp he).resolve_left
          (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    _ = _ := by rw [← sum_filter]; simp

variable {F : Type} [Field F] [Finite F] [DecidableEq F] {n : ℕ}

def zeros (x : PauliWord F n) : Finset (Fin n) :=
  univ.filter fun i => x i = 0

def points (C : AddSubgroup (PauliWord F n)) : Finset (PauliWord F n) :=
  (Set.toFinite {x : PauliWord F n | x ∈ C ∧ x ≠ 0}).toFinset

def row (C : AddSubgroup (PauliWord F n))
    (s t : Finset (Fin n)) (u : F × F) : Finset (PauliWord F n) :=
  (points C).filter fun x => s ⊆ zeros x ∧ ∀ i ∈ t, x i = u

def AxisCover (C : AddSubgroup (PauliWord F n)) (m : ℕ) : Prop :=
  ∀ x ∈ points C, (zeros x).card ≠ m

abbrev A (C : AddSubgroup (PauliWord F n)) (m : ℕ) : Prop :=
  AxisCover C m

def J (C : AddSubgroup (PauliWord F n))
    (s : Finset (Fin n)) (a : Fin n) (u : F × F) : ℕ :=
  ((row C s {a} u).filter fun x => (zeros x).card = s.card).card

def Grid (C : AddSubgroup (PauliWord F n)) (m : ℕ) : Prop :=
  (∀ x ∈ points C, (zeros x).card ≤ m + 1) ∧
  ∀ s t : Finset (Fin n), t.Nonempty → Disjoint s t →
    s.card + t.card = m + 1 → ∀ u : F × F, u ≠ 0 →
      (row C s t u).card = Nat.card F ^ 2 ∧
      (∑ x ∈ row C s t u, (zeros x).card) + (m + 1) =
        n + Nat.card F ^ 2 * s.card

def blocked (C : AddSubgroup (PauliWord F n))
    (s : Finset (Fin n)) : Finset C :=
  (Set.toFinite {x : C | ∀ i ∈ s, x.val i = 0}).toFinset

variable {p k m : ℕ} [Algebra (ZMod p) F]
    {C : AddSubgroup (PauliWord F n)}

lemma word_size (h : IsStabilizerQMDS p C k (m + 3))
    {s : Finset (Fin n)} (hs : s.card = m + 2) :
    Nat.card (↥s → F × F) = Nat.card C := by
  letI : Fintype F := Fintype.ofFinite F
  have he : Nat.card (↥s → F × F) = (Nat.card F ^ 2) ^ s.card := by
    simp [Nat.card_eq_fintype_card, Fintype.card_fun, pow_two]
  rw [he, ← pow_mul]
  apply Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.card_pos (α := F)) k)
  rw [← pow_add, h.2.1, show 2 * s.card + k = n by have := h.1; omega]

lemma exchange (hp : p.Prime)
    (h : IsStabilizerQMDS p C k (m + 3))
    {s t : Finset (Fin n)} (hs : s.card = m + 2) (hd : Disjoint s t) :
    (blocked C s).card ≤ ((blocked C t).filter fun x =>
      (k = 0 → x.val = 0) ∧ ∀ i ∉ s, x.val i = 0).card := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fintype F := Fintype.ofFinite F
  letI : Fintype C := Fintype.ofFinite C
  let e (x : ↥s → F × F) : PauliWord F n :=
    fun i => if hi : i ∈ s then x ⟨i, hi⟩ else 0
  have eo (x : ↥s → F × F) (i : Fin n) (hi : i ∉ s) :
      e x i = 0 := by simp [e, hi]
  have ea (x z : ↥s → F × F) : e (x + z) = e x + e z := by
    funext i
    by_cases hi : i ∈ s <;> simp [e, hi]
  let b (x : ↥s → F × F) (y : C) := traceSymplectic p (e x) y.val
  let L := univ.filter fun x : ↥s → F × F => ∀ y : C, b x y = 0
  let R := univ.filter fun y : C => ∀ x : ↥s → F × F, b x y = 0
  have hl := pulse_sum b (by
    intro x y z
    change traceSymplectic p (e x) (y.val + z.val) =
      traceSymplectic p (e x) y.val + traceSymplectic p (e x) z.val
    unfold traceSymplectic
    rw [← map_add, ← sum_add_distrib]
    apply congrArg (Algebra.trace (ZMod p) F)
    refine sum_congr rfl ?_
    intro i _
    change (e x i).2 * ((y.val i).1 + (z.val i).1) -
      (e x i).1 * ((y.val i).2 + (z.val i).2) = _
    ring) L (by simp [L])
  have hr := pulse_sum (fun (y : C) x => b x y) (by
    intro y x z
    change traceSymplectic p (e (x + z)) y.val =
      traceSymplectic p (e x) y.val + traceSymplectic p (e z) y.val
    rw [ea]
    unfold traceSymplectic
    rw [← map_add, ← sum_add_distrib]
    apply congrArg (Algebra.trace (ZMod p) F)
    refine sum_congr rfl ?_
    intro i _
    change ((e x i).2 + (e z i).2) * (y.val i).1 -
      ((e x i).1 + (e z i).1) * (y.val i).2 = _
    ring) R (by simp [R])
  have hc : Fintype.card (↥s → F × F) = Fintype.card C := by
    simpa only [Nat.card_eq_fintype_card] using word_size h hs
  rw [sum_comm, hr, hc] at hl
  have hpos : 0 < (Fintype.card C : ℤ) * ((p : ℤ) - 1) := by
    have := hp.two_le
    exact mul_pos (by exact_mod_cast Fintype.card_pos) (by omega)
  have hrl : R.card = L.card := by
    exact_mod_cast mul_right_cancel₀ hpos.ne' hl
  have sub : blocked C s ⊆ R := by
    intro y hy
    have hy' : ∀ i ∈ s, y.val i = 0 := by simpa [blocked] using hy
    refine mem_filter.mpr ⟨mem_univ _, fun x => ?_⟩
    change traceSymplectic p (e x) y.val = 0
    unfold traceSymplectic
    refine (congrArg (Algebra.trace (ZMod p) F) (sum_eq_zero ?_)).trans
      (map_zero _)
    intro i _
    by_cases hi : i ∈ s
    · simp [hy' i hi]
    · simp [eo x i hi]
  have short : ∀ x ∈ L, e x ∈ C ∧ (k = 0 → e x = 0) := by
    intro x hx
    have dual : e x ∈ symplecticDual p C := by
      intro y hy
      exact (mem_filter.mp hx).2 ⟨y, hy⟩
    have small : hammingNorm (e x) ≤ s.card := by
      change (univ.filter fun i => e x i ≠ 0).card ≤ s.card
      apply card_le_card
      intro i hi
      by_contra hni
      exact (mem_filter.mp hi).2 (eo x i hni)
    have bad : e x ∉ distanceWords p C k := by
      intro hw
      have hh : m + 3 ≤ hammingNorm (e x) :=
        h.2.2.2.2 ⟨e x, hw, rfl⟩
      omega
    by_cases hk : k = 0
    · have he : e x = 0 := by
        by_contra hn
        exact bad ⟨dual, by simpa [hk] using hn⟩
      exact ⟨by rw [he]; exact C.zero_mem, fun _ => he⟩
    · refine ⟨?_, fun he => (hk he).elim⟩
      by_contra hn
      exact bad ⟨dual, by simpa [hk] using hn⟩
  let g : (↥s → F × F) → C :=
    fun x => if hx : e x ∈ C then ⟨e x, hx⟩ else 0
  have gv : ∀ x ∈ L, (g x).val = e x := by
    intro x hx
    simp [g, (short x hx).1]
  have gi : Set.InjOn g (↑L : Set (↥s → F × F)) := by
    intro x hx y hy he
    have he' := congrArg (fun v : C => v.val) he
    change (g x).val = (g y).val at he'
    rw [gv x hx, gv y hy] at he'
    funext i
    simpa [e, i.property] using congrFun he' i.val
  refine (card_le_card sub).trans ?_
  rw [hrl, ← card_image_of_injOn gi]
  apply card_le_card
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  refine mem_filter.mpr ⟨?_, ?_, ?_⟩
  · have hz : ∀ i ∈ t, (g x).val i = 0 := by
      intro i hi
      rw [gv x hx]
      exact eo x i (fun his => disjoint_left.mp hd his hi)
    simpa [blocked] using hz
  · rw [gv x hx]
    exact (short x hx).2
  · rw [gv x hx]
    exact eo x

lemma exists_subset_cardinality_eq {α : Type} {s : Finset α}
    {r : ℕ} (h : r ≤ s.card) :
    ∃ t : Finset α, t ⊆ s ∧ t.card = r := by
  classical
  induction r with
  | zero => exact ⟨∅, empty_subset _, card_empty⟩
  | succ r ih =>
    obtain ⟨t, hts, ht⟩ := ih (by omega)
    have hpos : 0 < (s \ t).card := by
      rw [card_sdiff_of_subset hts]
      omega
    obtain ⟨a, ha⟩ := card_pos.mp hpos
    obtain ⟨has, hat⟩ := mem_sdiff.mp ha
    refine ⟨insert a t, insert_subset_iff.mpr ⟨has, hts⟩, ?_⟩
    rw [card_insert_of_notMem hat, ht]

lemma separation (hp : p.Prime)
    (h : IsStabilizerQMDS p C k (m + 3))
    (s : Finset (Fin n)) (hs : s.card = m + 2)
    (x : C) (hx : ∀ i ∈ s, x.val i = 0) : x.val = 0 := by
  have hb : x ∈ blocked C s := by simpa [blocked] using hx
  have aux : ∀ t : Finset (Fin n), t.card = m + 2 → Disjoint t s →
      (k = 0 → x.val = 0) ∧ ∀ i ∉ t, x.val i = 0 := by
    intro t ht hd
    have h₁ := exchange hp h ht hd
    have h₂ := exchange hp h hs hd.symm
    have he : ((blocked C s).filter fun y =>
        (k = 0 → y.val = 0) ∧ ∀ i ∉ t, y.val i = 0) = blocked C s := by
      apply eq_of_subset_of_card_le (filter_subset _ _)
      exact (h₂.trans (card_le_card (filter_subset _ _))).trans h₁
    exact (mem_filter.mp (show x ∈ (blocked C s).filter fun y =>
      (k = 0 → y.val = 0) ∧ ∀ i ∉ t, y.val i = 0 by rw [he]; exact hb)).2
  have hn := h.1
  by_cases hk : k = 0
  · obtain ⟨t, ht, hc⟩ := exists_subset_cardinality_eq
      (show m + 2 ≤ (sᶜ).card by rw [card_compl, Fintype.card_fin]; omega)
    exact (aux t hc (disjoint_left.mpr fun _ hi hj =>
      (mem_compl.mp (ht hi)) hj)).1 hk
  funext i
  by_cases hi : i ∈ s
  · exact hx i hi
  obtain ⟨t, ht, hc⟩ := exists_subset_cardinality_eq
    (show m + 2 ≤ ((insert i s)ᶜ).card by
      rw [card_compl, Fintype.card_fin, card_insert_of_notMem hi]; omega)
  have hd : Disjoint t s := disjoint_left.mpr fun j hj hjs =>
    (mem_compl.mp (ht hj)) (mem_insert_of_mem hjs)
  exact (aux t hc hd).2 i (fun hit =>
    (mem_compl.mp (ht hit)) (mem_insert_self _ _))

lemma interpolate (hp : p.Prime)
    (h : IsStabilizerQMDS p C k (m + 3))
    (D : Finset (Fin n)) (hD : D.card = m + 2) (f : Fin n → F × F) :
    ∃! x : PauliWord F n, x ∈ C ∧ ∀ i ∈ D, x i = f i := by
  classical
  letI : Fintype F := Fintype.ofFinite F
  letI : Fintype C := Fintype.ofFinite C
  let ev : C → (↥D → F × F) := fun x i => x.val i.val
  have inj : Function.Injective ev := by
    intro x y he
    apply sub_eq_zero.mp
    apply Subtype.ext
    apply separation hp h D hD
    intro i hi
    change x.val i - y.val i = 0
    exact sub_eq_zero.mpr (congrFun he ⟨i, hi⟩)
  have hc : Fintype.card (↥D → F × F) = Fintype.card C := by
    simpa only [Nat.card_eq_fintype_card] using word_size h hD
  have him : univ.image ev = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injective _ inj, card_univ, card_univ, hc]
  have hm : (fun i : ↥D => f i.val) ∈ univ.image ev := by
    rw [him]
    exact mem_univ _
  obtain ⟨x, _, hx⟩ := mem_image.mp hm
  refine ⟨x.val, ⟨x.property, fun i hi => congrFun hx ⟨i, hi⟩⟩, ?_⟩
  intro y hy
  have he : ev ⟨y, hy.1⟩ = ev x := by
    rw [hx]
    funext i
    exact hy.2 i.val i.property
  exact congrArg (fun z : C => z.val) (inj he)

lemma projection (p : ℕ) [Algebra (ZMod p) F]
    (C : AddSubgroup (PauliWord F n)) (k m : ℕ)
    (hp : p.Prime) (h : IsStabilizerQMDS p C k (m + 3)) :
    Grid C m := by
  classical
  letI : Fintype F := Fintype.ofFinite F
  constructor
  · intro x hx
    have hx' : x ∈ C ∧ x ≠ 0 := by simpa [points] using hx
    by_contra! hgt
    obtain ⟨s, hs, hc⟩ := exists_subset_cardinality_eq
      (show m + 2 ≤ (zeros x).card by omega)
    apply hx'.2
    apply separation hp h s hc ⟨x, hx'.1⟩
    intro i hi
    exact (mem_filter.mp (hs hi)).2
  intro s t ht hd hc u hu
  have hst : (s ∪ t).card = m + 1 := by rw [card_union_of_disjoint hd, hc]
  have fiber : ∀ i ∉ s ∪ t, ∀ v : F × F,
      ((row C s t u).filter fun x => x i = v).card = 1 := by
    intro i hi v
    let D := insert i (s ∪ t)
    let f : Fin n → F × F := fun j =>
      if j = i then v else if j ∈ s then 0 else u
    have hD : D.card = m + 2 := by
      rw [show D = insert i (s ∪ t) from rfl, card_insert_of_notMem hi, hst]
    obtain ⟨x, ⟨hx, hxf⟩, unique⟩ := interpolate hp h D hD f
    have xs : s ⊆ zeros x := by
      intro j hj
      have hji : j ≠ i := fun e => hi (e ▸ mem_union_left t hj)
      have he := hxf j (mem_insert_of_mem (mem_union_left t hj))
      simp [zeros, he, f, hji, hj]
    have xt : ∀ j ∈ t, x j = u := by
      intro j hj
      have hji : j ≠ i := fun e => hi (e ▸ mem_union_right s hj)
      have hjs : j ∉ s := fun hjs => disjoint_left.mp hd hjs hj
      simpa [f, hji, hjs] using hxf j (mem_insert_of_mem (mem_union_right s hj))
    have xi : x i = v := by simpa [f] using hxf i (mem_insert_self _ _)
    have xn : x ≠ 0 := by
      obtain ⟨j, hj⟩ := ht
      intro he
      exact hu ((xt j hj).symm.trans (by simp [he]))
    apply card_eq_one.mpr
    refine ⟨x, ?_⟩
    ext y
    rw [mem_singleton]
    constructor
    · intro hy
      obtain ⟨hyr, hyi⟩ := mem_filter.mp hy
      obtain ⟨hyp, hys, hyt⟩ := mem_filter.mp hyr
      have hyc : y ∈ C ∧ y ≠ 0 := by simpa [points] using hyp
      apply unique y
      refine ⟨hyc.1, ?_⟩
      intro j hj
      rcases mem_insert.mp hj with he | hj
      · simp [f, he, hyi]
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      rcases mem_union.mp hj with hjs | hjt
      · have hz := (mem_filter.mp (hys hjs)).2
        simp [f, hji, hjs, hz]
      · have hjs : j ∉ s := fun hjs => disjoint_left.mp hd hjs hjt
        simp [f, hji, hjs, hyt j hjt]
    · rintro rfl
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨by simpa [points] using And.intro hx xn, xs, xt⟩, xi⟩
  have hn := h.1
  have hout : 0 < ((s ∪ t)ᶜ).card := by
    rw [card_compl, Fintype.card_fin, hst]
    omega
  obtain ⟨a, ha⟩ := card_pos.mp hout
  have hrow : (row C s t u).card = Nat.card F ^ 2 := by
    calc
      _ = ∑ v : F × F, ((row C s t u).filter fun x => x a = v).card := by
        simp only [card_filter]
        rw [sum_comm]
        simp
      _ = _ := by
        simp [fiber a (mem_compl.mp ha), Nat.card_eq_fintype_card, pow_two]
  refine ⟨hrow, ?_⟩
  have counts : ∀ i : Fin n,
      ((row C s t u).filter fun x => x i = 0).card =
        (if i ∈ s then Nat.card F ^ 2 else 0) +
        (if i ∈ (s ∪ t)ᶜ then 1 else 0) := by
    intro i
    by_cases his : i ∈ s
    · have he : ((row C s t u).filter fun x => x i = 0) = row C s t u := by
        ext x
        rw [mem_filter]
        exact ⟨And.left, fun hx =>
          ⟨hx, (mem_filter.mp ((mem_filter.mp hx).2.1 his)).2⟩⟩
      simp [he, hrow, his]
    by_cases hit : i ∈ t
    · have he : ((row C s t u).filter fun x => x i = 0) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hr, hz⟩ := mem_filter.mp hx
        exact hu (((mem_filter.mp hr).2.2 i hit).symm.trans hz)
      simp [he, his, hit]
    · simp [fiber i (by simp [his, hit]) 0, his, hit]
  have mass : (∑ x ∈ row C s t u, (zeros x).card) =
      Nat.card F ^ 2 * s.card + ((s ∪ t)ᶜ).card := by
    have hmem (D : Finset (Fin n)) (c : ℕ) :
        (∑ i : Fin n, if i ∈ D then c else 0) = D.card * c := by
      have hf : (univ.filter fun i => i ∈ D) = D := by
        ext i
        simp only [mem_filter, mem_univ, true_and]
      rw [← sum_filter, hf, sum_const, smul_eq_mul]
    simp only [zeros, card_filter]
    rw [sum_comm]
    simp_rw [← card_filter, counts]
    rw [sum_add_distrib, hmem s, hmem (s ∪ t)ᶜ, mul_one,
      mul_comm s.card]
  rw [card_compl, Fintype.card_fin, hst] at mass
  omega

lemma excess (h : Grid C m)
    (s t : Finset (Fin n)) (ht : t.Nonempty) (hd : Disjoint s t)
    (hc : s.card + t.card = m + 1) (u : F × F) (hu : u ≠ 0) :
    (∑ x ∈ row C s t u, ((zeros x).card - s.card)) = n - (m + 1) := by
  obtain ⟨hr, hm⟩ := h.2 s t ht hd hc u hu
  have he : (∑ x ∈ row C s t u, ((zeros x).card - s.card)) +
      Nat.card F ^ 2 * s.card = ∑ x ∈ row C s t u, (zeros x).card := by
    rw [← hr, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro x hx
    exact Nat.sub_add_cancel (card_le_card (mem_filter.mp hx).2.1)
  omega

lemma axis_law (h : Grid C m) (hmn : m < n) :
    n + 2 ≤ Nat.card F ^ 2 + (m + 3) ∧
    (A C m ↔ n + 2 = Nat.card F ^ 2 + (m + 3)) ∧
    ∀ s : Finset (Fin n), s.card = m → ∀ a ∉ s,
      ∀ u : F × F, u ≠ 0 →
        J C s a u + n + 2 = Nat.card F ^ 2 + (m + 3) := by
  have hJ : ∀ s : Finset (Fin n), s.card = m → ∀ a ∉ s,
      ∀ u : F × F, u ≠ 0 →
        J C s a u + n + 2 = Nat.card F ^ 2 + (m + 3) := by
    intro s hs a ha u hu
    obtain ⟨hc, hmass⟩ :=
      h.2 s {a} ⟨a, by simp⟩ (by simp [ha]) (by simp [hs]) u hu
    have hsum : J C s a u + (∑ x ∈ row C s {a} u, (zeros x).card) =
        Nat.card F ^ 2 * (m + 1) := by
      unfold J
      rw [card_filter, ← sum_add_distrib]
      calc
        _ = ∑ _x ∈ row C s {a} u, (m + 1) := by
          refine sum_congr rfl ?_
          intro x hx
          obtain ⟨hw, hsx, _⟩ := mem_filter.mp hx
          have hlo := card_le_card hsx
          have hhi := h.1 x hw
          split <;> omega
        _ = _ := by simp [hc, smul_eq_mul]
    rw [hs] at hmass
    rw [Nat.mul_add, Nat.mul_one] at hsum
    omega
  have hout : ∀ s : Finset (Fin n), s.card = m → ∃ a : Fin n, a ∉ s := by
    intro s hs
    have hpos : 0 < (sᶜ).card := by
      rw [card_compl, Fintype.card_fin]
      omega
    obtain ⟨a, ha⟩ := card_pos.mp hpos
    exact ⟨a, mem_compl.mp ha⟩
  obtain ⟨s, _, hs⟩ := exists_subset_cardinality_eq
    (show m ≤ (univ : Finset (Fin n)).card by simp; omega)
  obtain ⟨a, ha⟩ := hout s hs
  obtain ⟨u, hu⟩ := exists_ne (0 : F × F)
  have hbase := hJ s hs a ha u hu
  refine ⟨by omega, ?_, hJ⟩
  constructor
  · intro hA
    have hjz : J C s a u = 0 := by
      by_contra hne
      obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
      obtain ⟨hr, hz⟩ := mem_filter.mp hx
      exact hA x (mem_filter.mp hr).1 (hz.trans hs)
    omega
  · intro heq x hx hz
    obtain ⟨b, hb⟩ := hout (zeros x) hz
    have hxb : x b ≠ 0 := by simpa [zeros] using hb
    have he := hJ (zeros x) hz b hb (x b) hxb
    have hpos : 0 < J C (zeros x) b (x b) := by
      have hr : x ∈ row C (zeros x) {b} (x b) :=
        mem_filter.mpr ⟨hx, by simp, by simp⟩
      exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hr, rfl⟩⟩
    omega

lemma choose_two {r : ℕ} (hn : r + 2 ≤ n) :
    ∃ s t : Finset (Fin n), s.card = r ∧ t.card = 2 ∧ Disjoint s t := by
  obtain ⟨s, _, hs⟩ := exists_subset_cardinality_eq
    (show r ≤ (univ : Finset (Fin n)).card by simp; omega)
  obtain ⟨t, ht, hc⟩ := exists_subset_cardinality_eq
    (show 2 ≤ (sᶜ).card by rw [card_compl, Fintype.card_fin]; omega)
  exact ⟨s, t, hs, hc, disjoint_left.mpr fun _ hi hj =>
    (mem_compl.mp (ht hj)) hi⟩

lemma even_of_cover (h : Grid C m) (hm : 1 ≤ m) (hn : m < n)
    (hA : A C m) : Even (Nat.card F) := by
  have he := (axis_law h hn).2.1.mp hA
  obtain ⟨s, t, hs, ht, hd⟩ := choose_two
    (show m - 1 + 2 ≤ n by omega)
  obtain ⟨u, hu⟩ := exists_ne (0 : F × F)
  have hr := excess h s t (card_pos.mp (by omega)) hd (by omega) u hu
  have hdv : 2 ∣ ∑ x ∈ row C s t u, ((zeros x).card - s.card) := by
    apply dvd_sum
    intro x hx
    obtain ⟨hw, hsub, _⟩ := mem_filter.mp hx
    have hlo := card_le_card hsub
    have hhi := h.1 x hw
    have hne := hA x hw
    omega
  have hsq : 2 ∣ Nat.card F ^ 2 := by omega
  obtain ⟨b, hb⟩ := Nat.prime_two.dvd_of_dvd_pow hsq
  exact ⟨b, by omega⟩

lemma triple_divisibility (h : Grid C m) (hm : 2 ≤ m)
    (hn : m < n) (hA : A C m) :
    3 ∣ (Nat.card F ^ 2 + 1) * Nat.card F ^ 2 := by
  have he := (axis_law h hn).2.1.mp hA
  obtain ⟨s, t, hs, ht, hd⟩ := choose_two
    (show m - 2 + 2 ≤ n by omega)
  obtain ⟨u, hu⟩ := exists_ne (0 : F × F)
  let I := (s ∪ t)ᶜ
  let V := row C s t u
  let w := fun x : PauliWord F n => (zeros x).card - (s.card + 1)
  have hI : I.card = Nat.card F ^ 2 + 1 := by
    unfold I
    rw [card_compl, Fintype.card_fin, card_union_of_disjoint hd]
    omega
  have hc : ∀ i ∈ I, (∑ x ∈ V, if i ∈ zeros x then w x else 0) =
      Nat.card F ^ 2 := by
    intro i hi
    have hi' := mem_compl.mp hi
    have his : i ∉ s := fun h' => hi' (mem_union_left _ h')
    have hit : i ∉ t := fun h' => hi' (mem_union_right _ h')
    have hdi : Disjoint (insert i s) t := by simp [hit, hd]
    have hci := card_insert_of_notMem his
    have hf : (V.filter fun x => i ∈ zeros x) = row C (insert i s) t u := by
      ext x
      simp only [V, row, mem_filter, insert_subset_iff]
      tauto
    rw [← sum_filter, hf]
    have hr := excess h (insert i s) t (card_pos.mp (by omega))
      hdi (by omega) u hu
    rw [hci] at hr
    unfold w
    exact hr.trans (by omega)
  have hsum : (∑ x ∈ V, ∑ i ∈ I, if i ∈ zeros x then w x else 0) =
      (Nat.card F ^ 2 + 1) * Nat.card F ^ 2 := by
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ I, Nat.card F ^ 2 := sum_congr rfl hc
      _ = _ := by simp [hI, smul_eq_mul]
  rw [← hsum]
  apply dvd_sum
  intro x hx
  obtain ⟨hw, hsx, htx⟩ := mem_filter.mp hx
  have hf : (I.filter fun i => i ∈ zeros x) = zeros x \ s := by
    ext i
    have ht' : i ∈ t → i ∉ zeros x := by
      intro hit hiz
      exact hu ((htx i hit).symm.trans (mem_filter.mp hiz).2)
    simp only [I, mem_filter, mem_compl, mem_union, mem_sdiff]
    tauto
  rw [← sum_filter, hf, sum_const, smul_eq_mul, card_sdiff_of_subset hsx]
  have hlo := card_le_card hsx
  have hhi := h.1 x hw
  have hne := hA x hw
  have hcases : w x = 0 ∨ (zeros x).card - s.card = 3 := by
    unfold w
    omega
  rcases hcases with hz | hz
  · rw [hz, mul_zero]
    exact dvd_zero _
  · rw [hz]
    exact dvd_mul_right _ _

lemma no_cover (hp : p.Prime) (h : Grid C m)
    (hm : 2 ≤ m) (hn : m < n) (hA : A C m)
    [Algebra (ZMod p) F] : False := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fintype F := Fintype.ofFinite F
  have hq : Nat.card F = p ^ Module.finrank (ZMod p) F := by
    let b := Module.finBasis (ZMod p) F
    rw [Nat.card_eq_fintype_card, Fintype.card_congr b.equivFun.toEquiv,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]
  obtain ⟨a, ha⟩ := even_of_cover h (by omega) hn hA
  have htwo : 2 ∣ Nat.card F := ⟨a, by omega⟩
  rw [hq] at htwo
  have hp2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.prime_two.dvd_of_dvd_pow htwo)
  have hthree : ¬3 ∣ Nat.card F := by
    rw [hq]
    intro hd
    have hd' : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow hd
    rw [← hp2] at hd'
    exact (by decide : ¬3 ∣ 2) hd'
  have hmod : Nat.card F ^ 2 % 3 = 1 := by
    have hr : Nat.card F % 3 = 1 ∨ Nat.card F % 3 = 2 := by omega
    rw [pow_two, Nat.mul_mod]
    rcases hr with hr | hr <;> rw [hr] <;> decide
  have hd := Nat.dvd_iff_mod_eq_zero.mp (triple_divisibility h hm hn hA)
  rw [Nat.mul_mod, Nat.add_mod, hmod] at hd
  norm_num at hd

end

end Stage3Shunt

/-- The exceptional case at distance four and the reduced range at larger distances. -/
theorem quantum_mds_partial {F : Type} [Field F] {n : ℕ}
    (p : ℕ) [Finite F] [Algebra (ZMod p) F] [DecidableEq F]
    (C : AddSubgroup (PauliWord F n)) (k d : ℕ) :
    p.Prime → 3 ≤ d → IsStabilizerQMDS p C k d →
      WithinBound (Nat.card F) n k d ∨
      (5 ≤ d ∧ Nat.card F ^ 2 + 2 ≤ n ∧ n + 3 ≤ Nat.card F ^ 2 + d) := by
  intro hp hd hQ
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 3 := ⟨d - 3, by omega⟩
  have hlen := hQ.1
  have h := Stage3Shunt.projection p C k m hp hQ
  obtain ⟨hbound, hcover, _⟩ := Stage3Shunt.axis_law h (by omega)
  by_cases hsmall : n ≤ Nat.card F ^ 2 + 1
  · exact Or.inl (Or.inl hsmall)
  by_cases hm : m = 1
  · subst m
    have hA := hcover.mpr (by omega)
    have heven := Stage3Shunt.even_of_cover h (by omega) (by omega) hA
    exact Or.inl (Or.inr ⟨heven, by omega, by omega, rfl⟩)
  have hm2 : 2 ≤ m := by omega
  have hne : n + 2 ≠ Nat.card F ^ 2 + (m + 3) := by
    intro he
    exact Stage3Shunt.no_cover hp h hm2 (by omega) (hcover.mpr he)
  exact Or.inr ⟨by omega, by omega, by omega⟩

/-- The Huber–Grassl bound for distances three and four. -/
theorem quantum_mds_le_four {F : Type} [Field F] {n : ℕ}
    (p : ℕ) [Finite F] [Algebra (ZMod p) F] [DecidableEq F]
    (C : AddSubgroup (PauliWord F n)) (k d : ℕ) :
    p.Prime → 3 ≤ d → d ≤ 4 → IsStabilizerQMDS p C k d →
      WithinBound (Nat.card F) n k d := by
  intro hp hd hu hQ
  rcases quantum_mds_partial p C k d hp hd hQ with hb | hr
  · exact hb
  · omega

theorem quantum_mds_iff_residual {F : Type} [Field F] {n : ℕ}
    (p : ℕ) [Finite F] [Algebra (ZMod p) F] [DecidableEq F]
    (C : AddSubgroup (PauliWord F n)) (k d : ℕ)
    (hp : p.Prime) (hd : 3 ≤ d) (hQ : IsStabilizerQMDS p C k d) :
    WithinBound (Nat.card F) n k d ↔
      ¬ (5 ≤ d ∧ Nat.card F ^ 2 + 2 ≤ n ∧
        n + 3 ≤ Nat.card F ^ 2 + d) := by
  constructor
  · intro hb hr
    rcases hb with hb | ⟨_, _, _, he⟩ <;> omega
  · intro hr
    exact (quantum_mds_partial p C k d hp hd hQ).resolve_right hr

end QuantumMDS
