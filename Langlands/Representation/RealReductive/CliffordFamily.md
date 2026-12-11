# A skew-Hermitian Clifford family of every size

Module: `Langlands.Representation.RealReductive.CliffordFamily`, namespace
`Langlands.RealReductive.DiracGL`.

For every `m` this module constructs matrices `γ_1, …, γ_m` of size `N = 2^m` with
`γ_a γ_b + γ_b γ_a = -2 δ_ab` and `γ_aᴴ = -γ_a`, that is a family satisfying
`Langlands.RealReductive.Dirac.IsCliffordFamily` (`isCliffordFamily_cliffordFamily`). This is
the Jordan–Wigner construction: on `(ℂ²)^{⊗ m}`, `γ_a = Z ⊗ ⋯ ⊗ Z ⊗ (iX) ⊗ 1 ⊗ ⋯ ⊗ 1` with
`iX` in slot `a`, `X` the flip and `Z = diag(1, -1)`.

## Implementation

`(ℂ²)^{⊗ m}` is modelled as functions on `Fin m → Bool`. `flipBit a s` flips the bit `a`, and
`bitSign a s = (-1)^{#{b < a : s b}}` is the sign of the `Z`-factors before slot `a`.
`jwMatrix a` is the matrix with entry `i · bitSign a s` at `(s, flipBit a s)` and `0`
elsewhere.

* `jwMatrix_anticomm`: the anticommutation relation, from `flipBit_comm`,
  `bitSign_flipBit_of_lt`/`bitSign_flipBit_of_gt` (flipping bit `b` changes the sign of slot
  `a` exactly when `b < a`) and `bitSign_mul_self`.
* `jwMatrix_conjTranspose`: skewness, from `star_bitSign` (the signs are real) and
  `flipBit_flipBit`.
* `cliffordDim m = card (Fin m → Bool)` and `cliffordFamily` transports the family to
  `Fin (cliffordDim m)` along `Fintype.equivFin` with `Matrix.reindexAlgEquiv`, which preserves
  products and conjugate transposes.
