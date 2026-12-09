# Characters as functions of the characteristic polynomial, and decay of character coefficients

Module `Langlands.Representation.RealReductive.UnitaryCartan.CharacterDecay`.

## Setting

`G = productUnitaryGroup ι n p`, `μG` a Haar measure on `G`, and
`χ = charpolyCoeffs ι n p : G → (ι → Fin n → ℂ)` the family of the coefficients of `X ^ k`,
`k < n`, of the characteristic polynomials of the factors. For a family `λ : ι → Fin n → ℤ` of
weights, `χ_λ = unitaryCharacter ι n p λ` is the Jacobi–Trudi expression
`∏_i det(g_i) ^ {m_i} · det(h_{λ_{i a} - m_i - a + b}(g_i))_{a, b}` of the module
`Langlands.Representation.RealReductive.UnitaryCartan.CasimirShift`, with `m_i = lastWeight (λ i)`
and `h_k(g_i)` the coefficient of `t ^ k` in `det(1 - t g_i)⁻¹`. `c(λ) = unitaryCasimirEigenvalue λ`
and `s_λ = torusSchurValue ι n λ` is the Schur function on the angle coordinates of the diagonal
torus (module `Langlands.Representation.RealReductive.UnitaryCartan.TorusSchurCompleteness`).

The module has three parts: `χ_λ` is a smooth function of `χ`; on the diagonal torus `χ_λ` is `s_λ`;
and the coefficients `∫_G f · conj(χ_λ)` of a test function with the non-elliptic vanishing
property decay faster than every power of the weights, assuming two statements from the Library as
hypotheses: the Casimir shift `UnitaryCasimirShiftStatement ι n p` and the derivative bound
`TorusSchurDerivativeBoundStatement ι n` (module
`Langlands.Representation.RealReductive.UnitaryCartan.TorusSchurAnalysis`).

## Definitions

- `coeffCompleteSymm z k`: for `k ≥ 0`, the coefficient of `t ^ k` in the inverse power series of
  the reverse polynomial of `coeffPolynomial z` (that reverse is `∏_a (1 - r_a t)` over the roots
  `r_a`), and `0` for `k < 0`. This is `h_k` of the roots of `coeffPolynomial z`.
- `detCoeff z = (-1) ^ n · (coeffPolynomial z).coeff 0`, the determinant of a matrix with
  characteristic polynomial `coeffPolynomial z`.
- `unitPow w m`: `w ^ m` for `m ≥ 0` and `conj(w) ^ (-m)` for `m < 0`.
- `coeffCharacter λ z = ∏_i unitPow (detCoeff (z i)) m_i · det(coeffCompleteSymm (z i)
  (λ_{i a} - m_i - a + b))_{a, b}` and `coeffCharacterConj λ z = conj(coeffCharacter λ z)`.

## Results

Smoothness in the coefficients.

- `contDiff_coeff_coeffPolynomial`, `contDiff_coeff_reverse_coeffPolynomial`: the coefficients of
  `coeffPolynomial z` and of its reverse are smooth in `z`.
- `constantCoeff_reverse_coeffPolynomial`: the reverse has constant coefficient `1`.
- `contDiff_coeff_inv_reverse_coeffPolynomial`, `contDiff_coeffCompleteSymm`: the coefficients of
  the inverse power series are smooth in `z`, by strong induction on the degree through the
  recursion `PowerSeries.coeff_inv`.
- `contDiff_det_of`: a determinant of smooth entries is smooth (Leibniz formula).
- `contDiff_coeffCharacter`, `contDiff_coeffCharacterConj`: `coeffCharacter λ` and its conjugate
  are smooth (`ContDiff ℝ ∞`); the negative powers are conjugate powers, so no division occurs.

Characters on `G`.

- `det_mul_star_det_unitaryMatrices`: `det(g_i) · conj(det(g_i)) = 1` for `g ∈ G`, from
  `g_i J g_i^* J = 1` with `J² = 1` for the signature matrix `J`.
- `unitPow_eq_zpow`: if `w · conj(w) = 1` then `unitPow w m = w ^ m`.
- `coeffPolynomial_charpolyCoeffs`, `unitaryCompleteSymm_eq_coeffCompleteSymm`, `det_eq_detCoeff`:
  the polynomial, the complete symmetric functions and the determinant of `g_i` are read off from
  `χ(g)`.
- `unitaryCharacter_eq_coeffCharacter`: `χ_λ(g) = coeffCharacter λ (χ(g))` for `g ∈ G`.
- `star_unitaryCharacter_eq`: `conj(χ_λ(g)) = coeffCharacterConj λ (χ(g))`.

The diagonal torus.

- `reverse_X_sub_C_complex`, `reverse_prod_X_sub_C_complex`: the reverse of `∏_a (X - d_a)` is
  `∏_a (1 - d_a X)`.
- `unitaryCompleteSymm_torusPoint`: at `torusPoint θ`, `h_k` of the factor `i` is the complete
  symmetric polynomial `completeSymm (Fin n) ℂ k` evaluated at `(circlePoint (θ (i, a)))_a`. The
  characteristic polynomial of the diagonal matrix is `∏_a (X - z_a)`, its reverse is
  `∏_a (1 - z_a t)`, and `∑_m h_m(z) t^m` is the inverse of that product
  (`hsymm_series_mul_prod` in `Langlands.Representation.RankinSelberg.UnitaryExponentBound`).
- `unitaryCharacter_torusPoint`: `χ_λ(torusPoint θ) = s_λ(θ)`, using `det(diag z) = ∏_a z_a` and
  that evaluation commutes with determinants.
- `exists_unitaryCharacter_eq_torusSchurValue`: if `g` is regular and elliptic, then
  `χ_λ(g) = s_λ(θ)` for some angles `θ`: `g` is conjugate in `G` to a torus point
  (`exists_isConj_torusPoint`), so `χ(g)` equals `χ` of that point
  (`IsStablyConjugate.charpoly_eq`).

Casimir eigenvalues.

- `sum_mul_rho_nonneg`: for non-increasing `μ : Fin n → ℤ`, `∑_a μ_a (n - 1 - 2a) ≥ 0`. Reindexing
  by `a ↦ n - 1 - a` shows that twice the sum is
  `∑_a (μ_a - μ_{n-1-a}) ((n - 1 - a) - a)`, a sum of products of two factors of the same sign.
- `sum_sq_le_unitaryCasimirEigenvalue`: for non-increasing `λ_i`, `∑_{i,a} λ_{i a}² ≤ c(λ)`, since
  `c(λ) = ∑ λ_{i a}² + ∑_i ∑_a λ_{i a} (n - 1 - 2a)`.
- `one_add_sum_abs_sq_le`: `(1 + ∑ |λ_{i a}|)² ≤ 2 (1 + |ι| n) (1 + ∑ λ_{i a}²)` (Cauchy–Schwarz,
  `sq_sum_le_card_mul_sum_sq`).

Decay.

- `exists_casimir_iterate`: given `UnitaryCasimirShiftStatement ι n p`, a test function `f` with
  `HasSmoothNonEllipticCoeffVanishing ι n p μG f` and `k : ℕ`, there is a test function `f_k` with
  the same vanishing property and `∫ f_k conj(χ_λ) = (1 + c(λ)) ^ k ∫ f conj(χ_λ)` for every
  non-increasing `λ`. Induction on `k`: the shift `f'` of `f_k` multiplies the coefficients by
  `1 + c(λ)`, and its second clause turns `∫ f' (φ ∘ χ)` into `∫ f_k (ψ ∘ χ)` with
  `tsupport ψ ⊆ tsupport φ`, which vanishes when `φ` is admissible for the vanishing property.
- `exists_character_decay`: given `UnitaryCasimirShiftStatement ι n p`,
  `TorusSchurDerivativeBoundStatement ι n`, a test function `f` with the smooth non-elliptic
  vanishing property and `k : ℕ`, there is `C` with
  `‖∫_G f · conj(χ_λ) dμG‖ · (1 + ∑_{i,a} |λ_{i a}|) ^ k ≤ C` for every non-increasing `λ`.

## Proof of `exists_character_decay`

The order-`0` case of the derivative bound gives `C₀`, `d` with `|s_λ(θ)| ≤ C₀ (1 + S) ^ d`,
`S = ∑ |λ_{i a}|`. Let `m = d + k` and `f_m` as in `exists_casimir_iterate`. By
`star_unitaryCharacter_eq`, `∫ f_m conj(χ_λ) = ∫ f_m · (coeffCharacterConj λ ∘ χ)` with a smooth
`coeffCharacterConj λ`, so `integral_eq_setIntegral_elliptic` (module
`Langlands.Representation.RealReductive.UnitaryCartan.EllipticRestriction`) restricts the integral to
the elliptic set. Almost every point is regular (`measure_setOf_not_isRegularPoint`), and at
regular elliptic points `|χ_λ| ≤ max(C₀, 0) (1 + S) ^ d` by
`exists_unitaryCharacter_eq_torusSchurValue`. Hence
`(1 + c(λ)) ^ m |∫ f conj(χ_λ)| ≤ A max(C₀, 0) (1 + S) ^ d` with `A = ∫_G |f_m|`. Since
`(1 + S) ^ 2 ≤ K (1 + c(λ))` with `K = 2 (1 + |ι| n)` and `k + d ≤ 2m`,
`(1 + S) ^ {k + d} ≤ K ^ m (1 + c(λ)) ^ m`; dividing by `(1 + S) ^ d` gives the bound with
`C = K ^ m A max(C₀, 0)`.

## Mathematical origin

Writing the characters of `U(n)` through the complete symmetric functions of the eigenvalues is the
Jacobi–Trudi formula (Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., I.(3.4)).
The rapid decay of the Fourier coefficients of a smooth class function on a compact Lie group,
obtained by repeated application of the Casimir operator, is classical (e.g. Sugiura, *Fourier
series of smooth functions on compact Lie groups*, Osaka J. Math. 8 (1971)); here it is applied to
the test functions on the non-compact group `G` that pair with characters only through their
elliptic part, which is the setting of Shelstad, *Orbital integrals, endoscopic groups and
L-indistinguishability for real groups* (1983), §2.9.
