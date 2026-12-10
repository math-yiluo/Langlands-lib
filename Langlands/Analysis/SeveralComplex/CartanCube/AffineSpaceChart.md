# Polynomial coordinates on complex affine space and on relative affine space

Module `Langlands.Analysis.SeveralComplex.CartanCube.AffineSpaceChart`, namespace
`Langlands.Analysis.SeveralComplex.CartanCube`.

The affine spaces appearing in `ComplexCartanPolydiscSectionLiftingStatement` (module
`Langlands.Cohomology.ArtinComparison.ComplexCartanPolydiscSectionLifting`) have polynomial rings
as rings of global functions, so module `GlobalChart` gives them global holomorphic charts. This
module provides the identifications and compares the coordinates with
`complexAffineCoordinateHomeomorph`.

## Results

- `coe_eqMpr_homeomorph`: transporting a homeomorphism along an equality of topologies on its
  source does not change the underlying function.
- An instance `IsAffine complexBasePoint.left`.
- `complexAffineSpecIso ι : ringTest ℂ (MvPolynomial ι ℂ) ≅ complexAffineSpaceOfCoordinates ι`
  and `complexAffineCoordinateAlgEquiv ι : MvPolynomial ι ℂ ≃ₐ[ℂ] AffineCoordinateRing ℂ
  (complexAffineSpaceOfCoordinates ι)`.
- `complexAffineCoordinateHomeomorph_apply`: `complexAffineCoordinateHomeomorph ι y =
  polyCoord (complexAffineCoordinateAlgEquiv ι) y`.
- For an affine complex scheme `B` with `Φ : MvPolynomial ι ℂ ≃ₐ[ℂ] AffineCoordinateRing ℂ B`:
  `relCoordFun κ Φ : κ ⊕ ι → AffineCoordinateRing ℂ (affineSpaceOver κ B)`, the fibre
  coordinates `AffineSpace.coord` and the pullbacks of the base coordinates `Φ (X j)`;
  `bijective_eval₂Hom_coord` (over an affine base `S`, the global functions of `𝔸(κ; S)` are the
  polynomials in the fibre coordinates over the global functions of `S`); `baseRingHom`,
  `relEvalHom`, `relEvalHom_eq`, `bijective_aeval_relCoordFun`.
- `relPolyEquiv κ Φ : MvPolynomial (κ ⊕ ι) ℂ ≃ₐ[ℂ] AffineCoordinateRing ℂ (affineSpaceOver κ B)`,
  evaluation at `relCoordFun κ Φ` (`relPolyEquiv_X`).
- `polyCoord_relPolyEquiv_inr`: the base coordinates of a point `y` of the relative affine space
  are the coordinates of its projection: `polyCoord (relPolyEquiv κ Φ) y (Sum.inr j) =
  polyCoord Φ (complexPointMap (affineSpaceOverProj κ B) y) j`.

## Proofs

`complexAffineCoordinateHomeomorph_apply` unfolds the definition of
`complexAffineCoordinateHomeomorph` (a composite of homeomorphisms transported along
`schemePointTopology_eq_affine`, handled by `coe_eqMpr_homeomorph`) and compares both sides on
each variable using the naturality of `affineSchemePointEquiv` along `complexAffineSpecIso`.
`bijective_eval₂Hom_coord` is Mathlib's `AffineSpace.isoOfIsAffine` on global sections;
`relEvalHom_eq` factors evaluation at `relCoordFun κ Φ` through `MvPolynomial.sumAlgEquiv` and
the coefficient map `MvPolynomial.map (baseRingHom Φ)`, which gives
`bijective_aeval_relCoordFun`.
`polyCoord_relPolyEquiv_inr` is the naturality of `affineSchemePointEquiv` along the projection.
