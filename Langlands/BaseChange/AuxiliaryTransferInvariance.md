# Invariance properties of the induction transfer factor

Let `E/F` be an extension, `b` an `F`-basis of `E` indexed by `Fin d`, `σ` an
`F`-automorphism of `E`, `κ` a character of `Fˣ`, `e₀ ∈ E`, and
`Δ = inductionTransferFactor b κ σ e₀` the transfer factor
`Δ^{H,1} Δ^{H,2}` of Henniart–Herb, *Automorphic induction for GL(n)*,
§§3.2–3.3 (printed pp. 139–140), on `GL_m(E)`. This module proves its invariance
properties.

## Statements

* `coeff_comp_C_mul_X`: `(p(aX))_i = a^i p_i`.
* `charpoly_smul_eq_scaleRoots`: `charpoly(z A) = charpoly(A).scaleRoots z`
  for `z ≠ 0`.
* `scalar_mul_val`, `charpolyResultant_scalar_mul`:
  `r(z x, z y) = z^{m·m} r(x, y)` for a scalar `z ∈ Eˣ`.
* `pairCount d = Σ_{i < d} #{j : i < j}` is the number of ordered pairs, and
  `orderedPairProduct_mul_const`.
* `cyclicResultantProduct_fieldScalar_mul`:
  `Δ̃(c γ) = c^{m·m·pairCount d} Δ̃(γ)` for `c ∈ Fˣ` (`fieldScalar`).
* `cyclicResultantProduct_conj`: `Δ̃(y⁻¹ γ y) = Δ̃(γ)`.
* `exists_pow_eq`: in a cyclic extension every automorphism is a power of the
  generator; `cyclicResultantProduct_entrywiseAut`: `Δ̃(τ γ) = τ(Δ̃(γ))`.
* `inductionTransferFactorTwo_eq_of_algebraMap`,
  `inductionTransferFactorTwo_eq_zero`: the two cases of the definition of
  `Δ^{H,2}`.
* `inductionTransferFactorTwo_conj`,
  `inductionTransferFactorTwo_fieldScalar_mul`
  (`Δ^{H,2}(c γ) = κ(c)^{m·m·pairCount d} Δ^{H,2}(γ)`),
  `inductionTransferFactorTwo_entrywiseAut` (Galois invariance, if
  `σ e₀ = (-1)^{m(d-1)} e₀` and `κ(-1) = 1`).
* `basisChange b b' m`, `toMatrixAlgEquiv_eq_toMatrix`,
  `restrictionEmbedding_eq_basisChange`: the restrictions for two bases are
  conjugate by the change-of-basis matrix.
* `weylDiscriminant_conj'`, `inductionTransferFactorOne_conj`,
  `inductionTransferFactorOne_entrywiseAut`,
  `inductionTransferFactorOne_fieldScalar_mul`,
  `inductionTransferFactorOne_basis`: the corresponding properties of
  `Δ^{H,1}`.
* `inductionTransferFactor_conj`, `inductionTransferFactor_entrywiseAut`,
  `inductionTransferFactor_fieldScalar_mul`, `inductionTransferFactor_basis`:
  for the transfer factor `Δ`: invariance under conjugation and under the
  Galois action, `Δ(c γ) = κ(c)^{m·m·pairCount d} Δ(γ)`, and independence of
  the basis.

## Proof

* `charpoly(z A)` is computed in `charpoly_smul` of
  `Langlands.BaseChange.AuxiliaryRegularElliptic`; comparing coefficients
  gives `scaleRoots`, and `Polynomial.resultant_scaleRoots` gives the
  homogeneity of resultants. A scalar `c ∈ Fˣ` is fixed by the Galois action
  (`entrywiseAut_fieldScalar`).
* Conjugation does not change characteristic polynomials
  (`Matrix.charpoly_mul_comm`), and commutes with the entrywise Galois action.
* Every `τ` is `σ^k`, which commutes with the `σ^i`; so `Δ̃(τ γ) = τ(Δ̃(γ))`.
  Since `τ(e₀) = s e₀` with `s = (-1)^{km(d-1)}`, `e₀ Δ̃(τγ) = s τ(e₀ Δ̃(γ))`,
  and `e₀ Δ̃(τ γ) ∈ F` exactly when `e₀ Δ̃(γ) ∈ F`, with values differing by
  `s`; `κ(s) = 1` because `κ(-1) = 1`.
* For `Δ^{H,1}`: the Weyl discriminant is invariant under conjugation
  (`weylDiscriminant_conj`) and scalars (`weylDiscriminant_scalar_mul`),
  commutes with field automorphisms (`map_weylDiscriminant`), the norm is
  invariant under automorphisms (`Algebra.norm_eq_of_algEquiv`), the
  restriction of `τ(γ)` is conjugate to that of `γ`
  (`restrictionEmbedding_entrywiseAut_galoisMatrixHom`), the restriction of a scalar `c` is
  the scalar `c` (`restrictionEmbedding_fieldScalar`), and restrictions for
  two bases are conjugate.
