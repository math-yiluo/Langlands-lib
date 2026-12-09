# Restriction of integrals to the elliptic set

Module `Langlands.Representation.RealReductive.UnitaryCartan.EllipticRestriction`.

## Setting

`G = productUnitaryGroup ι n p`, `μG` a Haar measure on `G`, and
`χ = charpolyCoeffs ι n p : G → (ι → Fin n → ℂ)` the family of the coefficients of `X ^ k`,
`k < n`, of the characteristic polynomials of the factors. Regularity (`IsRegularPoint`: all these
polynomials have simple roots) and ellipticity (`IsEllipticPoint`: all their roots have modulus
one) of `g` depend only on `χ(g)`. The module describes them by closed sets of coefficient
families and uses this to cut integrals down to the elliptic points.

## Definitions

- `coeffPolynomial z = X ^ n + ∑_{k < n} z_k X ^ k`, the monic polynomial of degree `n` with lower
  coefficients `z : Fin n → ℂ`.
- `ellipticCoeffs ι n`: the families `z` such that every root of every `coeffPolynomial (z i)` has
  modulus one.
- `singularCoeffs ι n`: the families `z` such that some `coeffPolynomial (z i)` has a repeated root.
- `HasSmoothNonEllipticCoeffVanishing ι n p μG f`: `∫_G f · (φ ∘ χ) dμG = 0` for every
  `φ` with `ContDiff ℝ ∞ φ` such that every `g` with `χ(g) ∈ tsupport φ` is regular and not
  elliptic.

## Results

- `coeffPolynomial_monic`, `natDegree_coeffPolynomial`: `coeffPolynomial z` is monic of degree `n`.
- `charpoly_eq_coeffPolynomial`: an `n × n` complex matrix `A` has
  `A.charpoly = coeffPolynomial (k ↦ A.charpoly.coeff k)`.
- `continuous_coeff_coeffPolynomial`: each coefficient of `coeffPolynomial z` is continuous in `z`.
- `continuous_resultant_of_continuous_coeff`: the resultant `resultant F H m l` (the determinant of
  the Sylvester matrix) of polynomials whose coefficients depend continuously on a parameter is
  continuous in the parameter.
- `roots_nodup_coeffPolynomial_iff`: `coeffPolynomial z` has simple roots iff the resultant of it
  and its derivative (with degrees `n` and `n - 1`) is nonzero.
- `pow_card_le_norm_prod_sub`: if `0 ≤ ε` and `ε ≤ |w - r|` for every element `r` of a
  multiset `s`, then
  `ε ^ |s| ≤ |∏_{r ∈ s} (w - r)|`.
- `isClosed_singularCoeffs`: `singularCoeffs ι n` is closed, as the finite union over `i` of the
  zero sets of the continuous resultants of `roots_nodup_coeffPolynomial_iff`.
- `isClosed_ellipticCoeffs`: `ellipticCoeffs ι n` is closed.
- `charpolyCoeffs_mem_ellipticCoeffs_iff`: `χ(g) ∈ ellipticCoeffs ι n ↔ IsEllipticPoint ι n p g`.
- `charpolyCoeffs_mem_singularCoeffs_iff`: `χ(g) ∈ singularCoeffs ι n ↔ ¬ IsRegularPoint ι n p g`.
- `HasNonEllipticCoeffVanishing.smooth`: the continuous form of the vanishing property (module
  `Langlands.Representation.RealReductive.UnitaryCartan.NonEllipticVanishing`) implies the smooth
  form.
- `integral_eq_setIntegral_elliptic`: let `h : G → ℂ` be continuous with compact support and
  `HasSmoothNonEllipticCoeffVanishing ι n p μG h`, and let `Θ` satisfy `ContDiff ℝ ∞ Θ`. Then

  `∫_G h(g) Θ(χ(g)) dμG = ∫_{g elliptic} h(g) Θ(χ(g)) dμG`.

## Proofs

Closedness of the elliptic set. Let `z ∉ ellipticCoeffs ι n`: some root `w` of
`P = coeffPolynomial (z i)` has `ε = |‖w‖ - 1| > 0`. The value at `w` of `coeffPolynomial (z' i)`
is continuous in `z'` and vanishes at `z' = z`, so near `z` it has modulus `< ε ^ n`. If all roots
`r` of `coeffPolynomial (z' i)` had modulus one, then `|w - r| ≥ |‖w‖ - ‖r‖| = ε` for each of its
`n` roots (counted with multiplicity), and the factorization of the monic polynomial over `ℂ`
would give `|coeffPolynomial (z' i) (w)| = ∏_r |w - r| ≥ ε ^ n` (`pow_card_le_norm_prod_sub`), a
contradiction. So a neighbourhood of `z` lies outside `ellipticCoeffs ι n`.

Restriction to the elliptic set. Put `C = ellipticCoeffs ι n ∪ singularCoeffs ι n`, a closed set,
and `U` its complement. By `IsOpen.exists_contDiff_support_eq` there is a smooth `b` with values in
`[0, 1]` whose support is exactly `U`. With the smooth step `Real.smoothTransition` (`0` on
`(-∞, 0]`, `1` on `[1, ∞)`, values in `[0, 1]`), the smooth cut-offs
`φ_j(z) = smoothTransition(2 (j + 1) b(z) - 1)` have topological support inside
`{b ≥ 1 / (2 (j + 1))} ⊆ U`; by the two membership criteria, every `g` with `χ(g) ∈ U` is regular
and not elliptic. The vanishing hypothesis applied to `Θ φ_j` gives
`∫_G h · (Θ ∘ χ) · (φ_j ∘ χ) dμG = 0` for every `j`. As `j → ∞`, `φ_j → 1_U` pointwise (for
`z ∈ U`, `b(z) > 0` and `φ_j(z) = 1` once `(j + 1) b(z) > 1`; for `z ∉ U`, `φ_j(z) = 0`), with the
integrable bound `|h · (Θ ∘ χ)|` (continuous with compact support). By dominated convergence the
integral of `h · (Θ ∘ χ)` over `χ⁻¹(U)` is `0`, so the integral over `G` equals the integral over
`χ⁻¹(C)`, which is the union of the elliptic points and the non-regular points. The latter form a
`μG`-null set (`measure_setOf_not_isRegularPoint`, module
`Langlands.Representation.RealReductive.UnitaryCartan.SingularNull`), so the integral over
`χ⁻¹(C)` equals the integral over the elliptic points.
