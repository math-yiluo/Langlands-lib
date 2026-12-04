# Galois conjugation and the restriction embedding of cyclic automorphic induction

Lean module: `Langlands.BaseChange.CyclicInductionGaloisConjugacy`.

Throughout, `E/F` is a field extension, `σ : E ≃ₐ[F] E` with `IsCyclicAlgebra σ d` (so `E/F` is
cyclic of degree `d` with generator `σ`), `b : Module.Basis (Fin d) F E`, and
`ι = restrictionEmbedding b m : GL_m(E) → GL_{md}(F)`. The entrywise action of
`τ ∈ Gal(E/F)` on `GL_m(E)` is `entrywiseAut τ m`, written `γ ↦ τ(γ)` below. These are the
algebraic facts used for the transfer condition in Henniart–Herb, *Automorphic induction for
GL(n) (over local non-archimedean fields)*, Duke Math. J. 78 (1995), §8.12 (printed p. 178).

## Conjugacy in `GL_{md}(F)` and Galois conjugacy

* `charpoly_entrywiseAut`: the characteristic polynomial of `τ(γ)` is that of `γ` with `τ`
  applied to its coefficients (`Matrix.charpoly_map`).
* `charpoly_restrictionEmbedding_map`: over `E`, the characteristic polynomial of `ι γ` is
  `∏_{i<d} charpoly(σ^i(γ))`. This rewrites the Library's `charpoly_restrictionMatrixAlgHom`.
* `exists_charpoly_eq_entrywiseAut`: if `ι γ'` and `ι s` have the same characteristic
  polynomial and that of `s` is irreducible over `E`, then
  `charpoly γ' = charpoly σ^e(s)` for some `e < d`. Proof: `charpoly γ'` (the `i = 0` factor of
  the product for `γ'`) divides `∏_i charpoly σ^i(s)`, whose factors are irreducible; an
  irreducible factor of `charpoly γ'` is associated to one of them, and degree comparison of
  monic polynomials of degree `m` gives equality.
* `exists_conj_entrywiseAut_of_restriction_conj` (Henniart–Herb, §8.12): if `charpoly s` is
  irreducible over `E`, `ι s` is regular semisimple and `ι γ' = x⁻¹ (ι s) x` for some
  `x ∈ GL_{md}(F)`, then `γ' = k⁻¹ σ^e(s) k` for some `e < d` and `k ∈ GL_m(E)`. The
  characteristic polynomial of `σ^e(s)` divides the separable polynomial `charpoly(ι s)`, so it
  is separable, and two matrices with the same separable characteristic polynomial are
  conjugate (`exists_matrix_conj_of_charpoly_eq_of_separable`).
* `charpoly_glConj` (conjugate elements of `GL_n(K)` have the same characteristic polynomial)
  and `irreducible_charpoly_entrywiseAut_iff` (`charpoly τ(g)` is irreducible if and only if
  `charpoly g` is).

## The Galois action through the restriction embedding

`coordinateFieldAut τ (Fin m)` (from the Library) is the `F`-linear map `τ` applied to every
coordinate of `E^m`. `restrictionGaloisMatrix b τ m` is its matrix in the basis
`restrictionColumnBasis b` of `E^m` over `F`, and `restrictionGaloisUnit b τ m` the same matrix in
`GL_{md}(F)`, with inverse `restrictionGaloisMatrix b τ⁻¹ m`; both are multiplicative in `τ`
(`restrictionGaloisMatrix_mul`, `restrictionGaloisUnit_mul`, `restrictionGaloisUnit_pow`).

* `restrictionEmbedding_entrywiseAut`: `ι(τ(h)) = S ι(h) S⁻¹` with
  `S = restrictionGaloisUnit b τ m`. As linear maps of `E^m`, `τ(h) ∘ τ = τ ∘ h`
  (`toLin'_map_mul_coordinateFieldAut`); take matrices in the basis `restrictionColumnBasis b`.
* `det_one_sub_smul_coordinateFieldAut`: `det_F(1 − t σ) = (1 − t^d)^m` on `E^m` for `t ∈ F`,
  from the Library's determinant formula `IsCyclicAlgebra.det_cyclicSemilinearDefect` applied to
  the scalar matrix `t`.
* `charpoly_coordinateFieldAut` (for infinite `F`): the characteristic polynomial of
  `coordinateFieldAut σ (Fin m)` over `F` is `(X^d − 1)^m`. For `u ≠ 0`,
  `det(u − σ) = u^{md} det(1 − u⁻¹σ) = (u^d − 1)^m`, and two polynomials that agree at infinitely
  many points are equal.
* `det_restrictionGaloisMatrix`, `determinant_restrictionGaloisUnit` (for infinite `F`): the
  determinant of `restrictionGaloisUnit b σ m` is `(−1)^{m(d−1)}`, the constant term of
  `(X^d − 1)^m` times `(−1)^{md}`.

## The transfer factor under Galois conjugation

The transfer factor `inductionTransferFactor b κ σ e₀` of the Library is the product of
`inductionTransferFactorOne b` (built from Weyl discriminants) and
`inductionTransferFactorTwo κ σ d e₀`, the value of `κ` at the unit `a ∈ Fˣ` with
`a = e₀ Δ̃(γ)`, where `Δ̃(γ) = cyclicResultantProduct σ d γ` (and `0` if there is no such `a`).

* `cyclicResultantProduct_entrywiseAut_pow`: `Δ̃(σ^e(γ)) = σ^e(Δ̃(γ))`.
* `pow_apply_cyclicResultantProduct`: `σ^e(Δ̃(γ)) = ((−1)^{m(d−1)})^e Δ̃(γ)`, by induction from the
  Library's `cyclicResultantProduct_map_generator`.
* `inductionTransferFactorTwo_eq_of_algebraMap`: the second factor is `κ(a)` whenever
  `a ∈ Fˣ` realizes `e₀ Δ̃(γ)`.
* `inductionSign m d` is `(−1)^{m(d−1)}` as an element of `Fˣ`.
* `inductionTransferFactorTwo_entrywiseAut_pow`: the second factor at `σ^e(γ)` is
  `κ(inductionSign m d)^e` times its value at `γ`. If `a` realizes `e₀ Δ̃(γ)`, then
  `inductionSign^e · a` realizes `e₀ Δ̃(σ^e γ)`; if no unit realizes one of them, none realizes
  the other and both factors are `0`.
* `inductionTransferFactorOne_entrywiseAut`: the first factor is invariant under every `τ`.
  The Weyl discriminant of `ι(τ(γ)) = S ι(γ) S⁻¹` is that of `ι(γ)`, and the Weyl discriminant
  of `τ(γ)` is `τ` of that of `γ`, which has the same norm to `F`.
* `inductionTransferFactor_entrywiseAut_pow` (Henniart–Herb, §8.12):
  `Δ(σ^e(γ)) = κ((−1)^{m(d−1)})^e Δ(γ)`.
