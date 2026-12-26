# Huber-Grassl Stabilizer Quantum MDS Bound for Minimum Distances Three and Four and Residual Window Reduction

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25664148.svg)](https://doi.org/10.5281/zenodo.25664148)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional Lean 4.37.1 + Mathlib v4.37.1 formalization (zero sorry, zero native_decide) proving the Huber-Grassl Quantum MDS conjecture (arXiv:1907.07733, Conjecture 12) for all stabilizer QMDS codes of minimum distance 3 <= d <= 4 over arbitrary finite fields (including the even-characteristic [[q^2 + 2, q^2 - 4, 4]]_q exception), and confining any hypothetical d >= 5 violation to the narrow window q^2 + 2 <= n <= q^2 + d - 3.

## Verified Theorems (`Lean 4.37.1`, `0 sorry`, `0 native_decide`)

- `QuantumMDS.quantum_mds_partial`
- `QuantumMDS.quantum_mds_le_four`
- `QuantumMDS.quantum_mds_iff_residual`
