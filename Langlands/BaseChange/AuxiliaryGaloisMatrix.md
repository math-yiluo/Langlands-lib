# The Galois matrices of restriction of scalars

Let `E/F` be a field extension, `b` an `F`-basis of `E` indexed by `Fin d`,
and `ι = restrictionEmbedding b m : GL_m(E) → GL_{md}(F)` the embedding of
Henniart–Herb, *Automorphic induction for GL(n)*, §3.1 (printed p. 139). An
`F`-automorphism `τ` of `E` acts on `GL_m(E)` entrywise (`entrywiseAut`).
This module realizes this action inside `GL_{md}(F)` by conjugation.

## Statements

* `entrywiseLinear m τ`: the `F`-linear endomorphism `v ↦ τ ∘ v` of `E^m`
  (`entrywiseLinear_apply`); `entrywiseLinearHom m` is the monoid
  homomorphism `τ ↦ entrywiseLinear m τ`.
* `galoisMatrixHom b m : Aut_F(E) →* GL_{md}(F)`: `s_τ` is the matrix of
  `v ↦ τ ∘ v` in the basis `restrictionColumnBasis b` of `E^m` used by
  `restrictionMatrixAlgHom` (`galoisMatrixHom_val`).
* `restrictionMatrixAlgHom_map_mul`: for `A ∈ M_m(E)`,
  `ι(τ(A)) s_τ = s_τ ι(A)` at the level of matrices.
* `restrictionEmbedding_entrywiseAut_galoisMatrixHom`: `ι(τ(x)) = s_τ ι(x) s_τ⁻¹` for
  `x ∈ GL_m(E)`.
* `galoisMatrixHom_pow_orderOf`: `s_τ ^ orderOf τ = 1`.

## Proof

By `restrictionMatrixAlgHom_eq_toMatrix`, `ι(A)` is the matrix, in the basis
`restrictionColumnBasis b`, of the `F`-linear map `v ↦ A v` of `E^m`. Since
`LinearMap.toMatrixAlgEquiv` is multiplicative, it suffices to check
`τ(A) (τ ∘ v) = τ ∘ (A v)`, which is
`Σ_j τ(A_{ij}) τ(v_j) = τ(Σ_j A_{ij} v_j)`. The map `τ ↦ s_τ` is a monoid
homomorphism, so `s_τ^{orderOf τ} = s_{τ^{orderOf τ}} = 1`.
