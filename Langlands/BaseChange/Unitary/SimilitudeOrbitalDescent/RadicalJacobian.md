# Haar measure on the parabolic radical under conjugation by the Levi

Let `C` be a similitude model over a nonarchimedean local field `F` of characteristic zero,
and `P` a standard Levi shape with parabolic radical `N = C.parabolicRadical P`. For `x` in
the standard Levi `M`, write `Ad(x)_r = C.layerConj P x r` for the adjoint action of `x` on
the skew-adjoint layer `C.skewLayer P r`, the matrices at block distance exactly `r + 1`. Let
`|·|` be the normalized absolute value of `F`.

This module computes two Haar scaling factors on `N` layer by layer and relates them to the
relative discriminant of `x`:

- the parabolic modulus `δ_P(x)`, the Haar character of `u ↦ x u x⁻¹` on `N`, is
  `∏_r |det Ad(x)_r|`;
- the twisted conjugation `u ↦ (x⁻¹ u x)⁻¹ u` maps a Haar measure of `N` to `J(x)⁻¹` times
  itself, with `J(x) = ∏_r |det(1 - Ad(x⁻¹)_r)|`;
- the relative discriminant `C.relativeDiscriminantAbs P x` is `δ_P(x) · J(x)²`.

These are the change-of-variables factors in the descent of orbital integrals to a Levi
subgroup [Labesse, Astérisque 257 (1999), pp. 90–91]. There the integral over `N` of
`f(u⁻¹ x u)` becomes an integral of `f(x n)` after the substitution `n = x⁻¹ u⁻¹ x u`.

## Coordinates

- `mulEquivHaarChar_congr_borel`: the Haar character `mulEquivHaarChar φ` of a topological
  group automorphism is the same for any two measurable structures that are both Borel.
- `layerMatrixMap r T` writes an endomorphism `T` of the `r`-th layer in the coordinates of
  `layerBasis P r`. It has the same determinant (`det_layerMatrixMap`). If `det T ≠ 0`,
  `layerMatrixEquiv r T hT` is the corresponding linear automorphism of `F^{layerDim P r}`
  (`layerMatrixEquiv_apply`, `det_layerMatrixEquiv`).
- `coe_distribHaarChar`, `coe_residueAbsoluteNNReal`,
  `distribHaarChar_eq_residueAbsoluteNNReal`: the scaling factor `distribHaarChar F a` of
  multiplication by `a ∈ Fˣ` on `F` is `|a|`, written as `residueAbsoluteNNReal F a`.
- `layerCoord_normalizerConj`: the layer coordinates of the conjugate `x g x⁻¹`, written as
  the image of `g` under `HaarModulus.normalizerConj`, are those of `g` transformed by
  `Ad(x)_r` (from `layerCoord_conj`).

## The modulus and the Jacobian

- `layerModulus x = ∏_{r < n} |det Ad(x)_r|` and
  `radicalJacobian x = ∏_{r < n} |det(1 - Ad(x⁻¹)_r)|`, as elements of `ℝ≥0`.
- `parabolicModulus_eq_closedNormalizerCharacter`: `C.parabolicModulus P x` equals
  `HaarModulus.closedNormalizerCharacter` of `N` at `x`. The two differ only in the choice of
  Borel measurable structure on `N`.
- `parabolicModulus_eq_layerModulus`: `C.parabolicModulus P x = layerModulus x`, for `F` with
  a scalar `y` whose powers tend to zero. The proof applies
  `HaarModulus.VectorFiltration.vectorFiltrationHaarModulus` to the filtration
  `radicalFiltration P r` (`r ≤ n`). Its inputs are the layer coordinates `layerCoord P r` with
  the properties proved in `RadicalLayers`, and the linear maps
  `layerMatrixEquiv r (Ad(x)_r)`. The compact open subgroups come from
  `exists_isCompact_openSubgroup`.
- `relativeDiscriminantAbs_eq_mul`: if the coefficient conjugation of `C` is not the identity,
  then `C.relativeDiscriminantAbs P x = layerModulus x · radicalJacobian x ²`. By
  `relativeDiscriminantAbs_eq` the discriminant is `√|det D(x)|` for the operator
  `D(x) = discOperator P x`. `det_discOperator` gives
  `det D(x) = ± ∏_r (det Ad(x)_r)² (det(1 - Ad(x⁻¹)_r))⁴`. The absolute value is
  multiplicative, and `√((δ J²)²) = δ J²`.
- `map_twistedConjugationMap_parabolicRadical`: let `det(1 - Ad(x⁻¹)_r) ≠ 0` for every `r`.
  Then every Haar measure `μ` on `N`, for any Borel measurable structure, satisfies
  `μ.map (u ↦ (x⁻¹ u x)⁻¹ u) = J(x)⁻¹ • μ`. The proof applies
  `HaarModulus.VectorFiltration.map_twistedConjugationMap_of_vectorFiltration` with the linear
  maps `layerMatrixEquiv r (1 - Ad(x⁻¹)_r)`. Its displacement factor
  `∏_r |det(1 - Ad(x⁻¹)_r)|⁻¹` is `J(x)⁻¹`. That theorem concerns the subgroup
  `radicalFiltration P 0`, which equals `N` (`radicalFiltration_zero`). The statement is
  carried over by substituting along this equality.

## Conjugation invariance

- `layerConj_mul` and `layerConj_one`: `x ↦ Ad(x)_r` is multiplicative on the standard Levi,
  so `det Ad(a⁻¹)_r · det Ad(a)_r = 1` (`det_layerConj_inv_mul_det`).
- `det_layerConj_conj`: `det Ad(a⁻¹ x a)_r = det Ad(x)_r`.
- `det_id_sub_layerConj_conj`: `det(1 - Ad((a⁻¹ x a)⁻¹)_r) = det(1 - Ad(x⁻¹)_r)`, because
  `1 - Ad((a⁻¹ x a)⁻¹)_r = Ad(a⁻¹)_r ∘ (1 - Ad(x⁻¹)_r) ∘ Ad(a)_r`.
- `relativeDiscriminantAbs_conj`: if the coefficient conjugation of `C` is not the identity,
  then `C.relativeDiscriminantAbs P (a⁻¹ x a) = C.relativeDiscriminantAbs P x` for `a, x` in
  the standard Levi. Both factors of `relativeDiscriminantAbs_eq_mul` are invariant by the two
  preceding lemmas.
