# The quasi-split `SU_3`: affine roots (proof)

This module proves `Langlands.Geometry.Building.SU3AffineRootsStatement` as
`Langlands.Geometry.Building.su3AffineRoots`. The statement is the description of the affine
roots of the quasi-split `SU_3` of a separable quadratic extension `E/F` of a nonarchimedean
local field in Kaletha–Prasad, *Bruhat–Tits theory*, Corollary 3.2.6, for the Library's model
`G = HermitianRoot.SchemeModel.groupScheme F E H w hw` and every KP building datum of `G`.
There are two cases, with the valuation normalized by `v(F^×) = ℤ`:

* if `E/F` is unramified, some point `x₀` of the apartment has
  `Ψ = {±a + ℤ, ±2a + ℤ}` with origin `x₀`;
* if `E/F` is ramified, some character `a` with `Φ(S, G) = {±a, ±2a}` and point `x₀` have
  `Ψ = {±a + ½ℤ, ±2a + ½ + ℤ}` with origin `x₀`.

## Declarations

* `normalizedMultiplicativeValuation_isHenselian`: the valuation ring of the normalized
  valuation `FML.normalizedMultiplicativeValuation F` is a Henselian local ring.
* `exists_fieldOrderUnits_eq_one`: there is a unit `ϖ ∈ F^×` of normalized order one.
* `KPApartmentData.exists_affineRoots_of_reindexOrder`: a description of the affine roots at a
  point, written in terms of the linear part and the value at the point, transfers from
  `D.reindexOrder h` back to `D`.
* `SU3Root.diagonal_mul_weylElement_mul_diagonal`: for `t` fixed by the involution,
  `diag(t, σ(t)/t, σ(t)⁻¹) · w · diag(t, σ(t)/t, σ(t)⁻¹) = w` for the anti-diagonal Weyl
  element `w` of `SU_3`.
* `su3AffineRoots_of_base`: both cases for any `ValuationBuildingData` of `G`.
* `su3AffineRoots : SU3AffineRootsStatement`.

## Proof of `su3AffineRoots_of_base`

Let `B` be the datum, with maximal split torus `i : S ⟶ G` and centralizer datum `Z`.

1. **Conjugation.** `maximalSplitTorusConjugacy` and
   `HermitianRoot.SchemeModel.isMaximalSplitTorus_cocharacter` give `g ∈ G(F)` and `e : S ≅ G_m`
   with `i ≫ inn(g) = e ≫ cocharacter`. The centralizer `Z.Z` is a torus by
   `isTorus_of_isRepresentedBy_torusCentralizer` applied to `isRepresentedBy_conj`. Let
   `b = conjRoot e = -e`.
2. **Relative roots.** `relativeRoots_image_of_transport` and
   `HermitianRoot.SchemeModel.relativeRoots_cocharacter` identify `Φ(S, G)` with the preimage
   of `{±1, ±2}` under the identification `characterLattice.congr` of `X^*(S)` with `X^*(G_m)`. So
   `Φ(S, G) = {b, -b, 2b, -2b}`. Through `gmEndEquiv` the character `b` has exponent `-1` and the
   roots have exponents `±1, ±2`. Hence no `m • c` with `m > 1` and `c ∈ Φ` equals `b`, and `b`
   is indivisible.
3. **Coordinates.** `algebraicSU3RootCoordinatesExistence` gives SU_3 rank-one coordinates `C`
   for `b`, with tower `C.extension / C.base` and a Weyl point in the normalizer. The coordinate
   valuation `w_C` is `FieldTheory.henselianSeparableAddValuation` of the normalized valuation.
   It is norm-calibrated (`IntegerValuation.isNormCalibrated_henselianSeparableAddValuation`)
   and conjugation invariant (`SU3Root.henselianSeparableAddValuation_quadratic_bar`). The
   apartment is reindexed to the integer order (`IntegerValuation.order_normalized`), and V6 is
   kept (`KPApartmentData.isOmegaCompatible_normalized`).
4. **Values.** Let `α = conjCharacter Z g e he`. For `z ∈ Z(F)`:
   * `characterNormOrder v α z = ord(N_{E/F}(α(z_E))) / 2` (`IntegerValuation.order_normalized`);
   * `w_C(t) = characterNormOrder v α (C.corootPoint t)` for `t ∈ C.extension^×`
     (`AlgebraicSU3RootCoordinates.eval_corootPoint` and
     `IntegerValuation.characterNormOrder_eq_eval` with `characterRestrict_conjCharacter`);
   * `w_C(χ_C(z)) = characterNormOrder v α z` for the positive root character `χ_C`
     (`IntegerValuation.IsNormCalibrated.apply_rationalCharacterEval` and
     `characterNormOrder_eq_eval` for `C.positive.restriction`).

   A uniformizer `ϖ` of `F` has `w_C(ϖ) = 1` (`FieldTheory.henselianSeparableAddValuation_base`).
5. **Unramified case.** Every `N_{E/F}(y)` has even order, so `w_C` is integer valued on
   `C.extension^×`. `AlgebraicSU3RootCoordinates.exists_unramifiedBasePoint` gives the base
   point for the reindexed apartment, and `exists_affineRoots_of_reindexOrder` transfers it.
6. **Ramified case.** `w_C` is a normalized quadratic valuation
   (`SU3Root.IsNormalizedQuadraticValuation`): it is conjugation invariant and takes the value
   `1` at `ϖ`. It is integer valued on `C.base`: for `a ∈ C.base^×` and `t = a`, the point
   `C.corootPoint t` satisfies `j(z) n j(z) = n` for the Weyl point `n`
   (`C.map_corootPoint`, `SU3Root.diagonal_mul_weylElement_mul_diagonal`), so
   `exists_norm_conjCharacter_eq_sq` makes the norm a square and the value an integer. By
   `IsNormalizedQuadraticValuation.integral_or_ramified`, either all values on `C.extension^×`
   are integers, or `w_C` is a ramified quadratic valuation. The first alternative fails. Take
   `y ∈ E^×` with `N_{E/F}(y)` of odd order (`IsRamifiedLocalQuadratic`) and `z ∈ Z(F)` with
   `α(z_E) = y` (`exists_conjCharacter_eval_eq`). Then `w_C(χ_C(z))` is half an odd integer.
   `AlgebraicSU3RootCoordinates.exists_ramifiedBasePoint` gives the ramified base point for `b`,
   transferred as in the unramified case.

The main lemma `su3AffineRoots_of_base` raises `maxHeartbeats` to `1600000`.
`su3AffineRoots` applies it to `D.base.toValuationBuildingData`. It does not use the hypothesis
`D.SatisfiesGroupAxioms`.

## Provenance

The statement is KP Corollary 3.2.6. The proof is internal and specific to the Library's
model. It does not follow KP's computation of the root-group filtrations. It reads the affine
roots from SU_3 rank-one coordinates (`AlgebraicSU3RootCoordinates`) and from explicit matrix
computations in the unitary model.
