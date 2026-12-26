# Exponential coordinates on a unipotent group in a fixed basis

The module `Langlands.Endoscopy.Weighted.RaoRadicalCoordinates` works in the
namespace `Langlands.GroupScheme.Unipotent`. It concerns an affine group `U` over
a field `F` together with unitriangular matrix coefficients
`K : UnitriangularCoefficients F (AffineCoordinates.hopfAlgebra U) n`. These are an
`n × n` upper unitriangular matrix of Hopf-algebra elements that generate the
coordinate algebra and have matrix comultiplication. The exponential `K.expPoint`
and logarithm `K.logPoint` on rational points come from
`Langlands.GroupScheme.Unipotent.ExponentialCoordinates`. This module proves three
things. The exponential coordinates satisfy the series condition `IsLieExponential`
of `Langlands.Endoscopy.Weighted.LocalExponential`. They can be read in an
arbitrary linear coordinate system of the Lie algebra. In that system the group
law is polynomial, and it is triangular along a flag stable under any given
automorphism. The module `Langlands.Endoscopy.Weighted.RaoRadicalProof` uses these
facts.

## Polynomial group law

`exists_polynomial_ulog_uexp_mul` takes linear maps
`A : (Fin m → F) →ₗ[F] Matrix (Fin r) (Fin r) F` and
`L : Matrix (Fin r) (Fin r) F →ₗ[F] (Fin m → F)` and a truncation order `N`. It
states that every coordinate of `L (ulog F N (uexp F N (A x) * uexp F N (A y)))` is
a polynomial in the coordinates of `(x, y)`. Here `uexp` and `ulog` are the
truncated exponential and logarithm series. The proof evaluates the same
expression over `MvPolynomial (Fin m ⊕ Fin m) F`, where each coordinate of `x` or
`y` becomes a variable. `map_uexp` and `map_ulog` commute the evaluation map with
the truncated series. Expanding `L` along the matrix units `Matrix.single a b 1`
then gives the polynomials.

## The exponential series is finite

- `adjoin_representationCoefficients`: the universal matrix coefficients of the
  representation `K.rep` generate the coordinate algebra `coordinateAlgebra U`.
  The proof compares the universal point with the point built from the
  coefficients `K.M`, using the injectivity `K.affineMatrix_rep_injective`, and
  then uses `K.adjoin_eq_top`.
- `translationDerivation_pow_coefficients`: let `X` be a tangent vector. The
  `n`-th power of its translation derivation kills every universal coefficient.
  The tangent matrix of `X` in `K.rep` lies in the strictly upper triangular
  matrices, so its `n`-th power is zero (`pow_eq_zero_of_mem_nfilt`).
  `coordinateMatrix_translationDerivation_pow` identifies the powers of the
  derivation on the coefficient matrix with the powers of the tangent matrix.
- `translationDerivation_locallyNilpotent`: the translation derivation is locally
  nilpotent on the whole coordinate algebra. The proof is an induction over the
  generators from the first item, and it treats products with the Leibniz formula
  for iterated derivations.
- `exists_dividedPower_eq_zero`: in every matrix representation `ρ`, the terms
  `(m!)⁻¹ • (ρ.kernelDifferential F X)^m` vanish for all large `m`. Their entries
  are values of powers of the derivation on the coefficients of `ρ`.

`isLieExponential_expPoint` assumes that `F` is a Hausdorff nonarchimedean
topological ring of characteristic zero whose topology comes from a uniform
additive group structure. It proves `IsLieExponential U X (K.expPoint (K.lieEquiv X))`.
Every exponential series is a finite sum, hence summable. `LocalExp.exists_rational_exp`
therefore gives a rational point `g` whose matrix is the sum of the series in every
representation. In `K.rep` the sum is `uexp F n` of the nilpotent tangent matrix,
which is the matrix of `K.expPoint (K.lieEquiv X)` (`K.rationalMatrix_expPoint`).
The injectivity `K.rationalMatrix_rep_injective` then gives
`g = K.expPoint (K.lieEquiv X)`.

## Coordinates in a given basis

`exists_expCoord` takes a linear isomorphism
`c : Additive (lieKernel U F) ≃ₗ[F] (Fin m → F)` and gives the rational points
`rationalPoints U` the point topology `rationalPointTopology F U.X`. It produces a
homeomorphism `E : (Fin m → F) ≃ₜ rationalPoints U` with the following properties:

- `E x = K.expPoint (K.lieEquiv (c.symm x))`, and `E (-x) = (E x)⁻¹`;
- every coordinate of `E.symm (E x * E y)` is a polynomial in `(x, y)`;
- for every endomorphism `a : U ⟶ U`,
  `rationalPoints.map a (E x) = E (c (Lie.targetMapLinear a F (c.symm x)))`;
- for every automorphism `α : U ≅ U` there is a chain of subspaces
  `W 0 = ⊤ ⊇ W 1 ⊇ … ⊇ W n = ⊥` of length the matrix size `n`. Each `W k` is
  stable under `c ∘ dα ∘ c⁻¹`, and for `s, t ∈ W k`,
  `E.symm (E (a + s) * E (b + t)) - E.symm (E a * E b) - (s + t) ∈ W (k + 1)`.

The map `E` is `K.expEquiv` after `b⁻¹`, where `b = c ∘ K.lieEquiv⁻¹`. The matrix
map of `K.rep` is a topological embedding (`K.isEmbedding_rationalMatrix`), and the
truncated exponential and logarithm are continuous, so `E` is continuous. For the
inverse, a linear left inverse of the inclusion of the Lie subspace of matrices
recovers coordinates from `ulog` of the matrix, and this shows continuity. The
inverse property is `expPoint_neg`. The polynomial law combines `logPoint_mul` with
`exists_polynomial_ulog_uexp_mul`. Naturality is `map_expPoint` together with
`lieEquiv_targetMapLinear`. The flag is the image under `b` of the flag `flag` of
the polynomial endomorphism `K.endo α.hom`. Its `k`-th step is the largest subspace
of the Lie algebra that is stable under the differential and lies in the `k`-th
superdiagonal step of the matrices. The Lie differential is injective
because `α` has an inverse (`diffLie_injective_of_inverse`), so `map_diffLie_flag`
gives stability. `logMul_perturb_mem_flag` gives the triangularity of the product.
