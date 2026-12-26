module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace QuantumMDS

abbrev PauliWord (F : Type*) (n : ℕ) := Fin n → F × F

noncomputable def traceSymplectic {F : Type*} [Field F] {n : ℕ}
    (p : ℕ) [Algebra (ZMod p) F] (x y : PauliWord F n) : ZMod p :=
  Algebra.trace (ZMod p) F (∑ i, ((x i).2 * (y i).1 - (x i).1 * (y i).2))

def symplecticDual {F : Type*} [Field F] {n : ℕ}
    (p : ℕ) [Algebra (ZMod p) F] (C : AddSubgroup (PauliWord F n)) :
    Set (PauliWord F n) :=
  {x | ∀ y ∈ C, traceSymplectic p x y = 0}

def distanceWords {F : Type*} [Field F] {n : ℕ}
    (p : ℕ) [Algebra (ZMod p) F] (C : AddSubgroup (PauliWord F n)) (k : ℕ) :
    Set (PauliWord F n) :=
  {x | x ∈ symplecticDual p C ∧ if k = 0 then x ≠ 0 else x ∉ C}

def IsStabilizerQMDS {F : Type*} [Field F] {n : ℕ}
    (p : ℕ) [Algebra (ZMod p) F] [DecidableEq F]
    (C : AddSubgroup (PauliWord F n)) (k d : ℕ) : Prop :=
  n + 2 = k + 2 * d ∧
    Nat.card C * Nat.card F ^ k = Nat.card F ^ n ∧
    (∀ x ∈ C, x ∈ symplecticDual p C) ∧
    IsLeast {w : ℕ | ∃ x ∈ distanceWords p C k, hammingNorm x = w} d

def WithinBound (q n k d : ℕ) : Prop :=
  n ≤ q ^ 2 + 1 ∨ (Even q ∧ n = q ^ 2 + 2 ∧ k + 4 = q ^ 2 ∧ d = 4)

end QuantumMDS

namespace QuantumMDS

theorem quantum_mds_partial {F : Type} [Field F] {n : ℕ}
    (p : ℕ) [Finite F] [Algebra (ZMod p) F] [DecidableEq F]
    (C : AddSubgroup (PauliWord F n)) (k d : ℕ) :
    p.Prime → 3 ≤ d → IsStabilizerQMDS p C k d →
      WithinBound (Nat.card F) n k d ∨
      (5 ≤ d ∧ Nat.card F ^ 2 + 2 ≤ n ∧ n + 3 ≤ Nat.card F ^ 2 + d) := by
  sorry

theorem quantum_mds_le_four {F : Type} [Field F] {n : ℕ}
    (p : ℕ) [Finite F] [Algebra (ZMod p) F] [DecidableEq F]
    (C : AddSubgroup (PauliWord F n)) (k d : ℕ) :
    p.Prime → 3 ≤ d → d ≤ 4 → IsStabilizerQMDS p C k d →
      WithinBound (Nat.card F) n k d := by
  sorry

theorem quantum_mds_iff_residual {F : Type} [Field F] {n : ℕ}
    (p : ℕ) [Finite F] [Algebra (ZMod p) F] [DecidableEq F]
    (C : AddSubgroup (PauliWord F n)) (k d : ℕ)
    (hp : p.Prime) (hd : 3 ≤ d) (hQ : IsStabilizerQMDS p C k d) :
    WithinBound (Nat.card F) n k d ↔
      ¬ (5 ≤ d ∧ Nat.card F ^ 2 + 2 ≤ n ∧
        n + 3 ≤ Nat.card F ^ 2 + d) := by
  sorry

end QuantumMDS
