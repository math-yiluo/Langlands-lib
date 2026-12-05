# Shifts of derived cone triangles

Module `Langlands.CategoryTheory.DerivedConeTriangleShift`, namespace `Langlands.DerivedCone`.

## Setting

Let `τ : F ⟶ G` be a natural transformation of additive functors between abelian categories
`C` and `D` with derived categories, and suppose `C` has K-injective resolutions. The derived cone
triangle `derivedConeTriangle τ : DerivedCategory C ⥤ Triangle (DerivedCategory D)` (module
`Langlands.CategoryTheory.DerivedConeTriangle`) sends the class of a K-injective complex `I` to the
image of the mapping cone triangle of `τ_I : F I ⟶ G I`.

## Main results

- `derivedConeTriangleShiftIso τ n` is a natural isomorphism
  `shiftFunctor n ⋙ derivedConeTriangle τ ≅ derivedConeTriangle τ ⋙ Triangle.shiftFunctor n`:
  the derived cone triangles commute with the shifts.
- `derivedConeTriangleExchange_shift` (and its third component
  `derivedConeTriangleExchange_shift_hom₃`): the shift isomorphisms of `τ` and `τ'` are compatible
  with the exchange `derivedConeTriangleExchange τ τ' t s a b comm γt γs` (module
  `Langlands.CategoryTheory.DerivedConeExchange`) when `Lt` and `Ls` commute with the shifts and
  the comparison isomorphisms `γt`, `γs` respect the shift structures:
  `Ls(ξ_K) ≫ (shift compatibility of Ls.mapTriangle) ≫ (Ex_K)[n] = Ex_{K[n]} ≫ T'(shift compatibility of Lt) ≫ ξ'_{Lt K}`.
- `derivedConeTriangleShiftIso_hom₁`: if `e : derivedConeTriangle τ ⋙ π₁ ≅ LF` is given on
  K-injective complexes by maps `N I : Q (F I) ⟶ LF (Q I)` compatible with the shifts, the first
  component of the shift isomorphism is, under `e`, the shift compatibility of `LF`.
- `derivedConeTriangleShiftIso_hom₂`: the same for the second vertex, for shifts with
  `n.negOnePow = 1`.

## Construction and proofs

On complexes, `mappingConeTriangleShiftCompIso τ n K` compares the mapping cone triangle of
`τ_{K[n]}` with that of `τ_K[n]` by `mappingCone.triangleMap` of the shift compatibilities of
`F` and `G` on complexes. Composing with the inverse of Mathlib's
`CochainComplex.mappingCone.shiftTriangleIso` gives the natural isomorphism
`mappingConeTriangleShiftIso τ n`. Its naturality uses `mappingCone_shiftIso_hom_naturality`, the
naturality of Mathlib's `mappingCone.shiftIso` in commutative squares, checked on the two summands
of the mapping cone in each degree. Its first component is the shift compatibility of `F`, and its
second component is that of `G` multiplied by `(-1)^n`, the sign of Mathlib's shifted mapping cone
triangle (`mappingConeTriangleShiftIso_hom_app_hom₁`, `mappingConeTriangleShiftIso_hom_app_hom₂`).

On K-injective complexes, the image of this isomorphism under `Q`, followed by the shift
compatibility of `Q` on triangles, gives `kInjectiveConeTriangleShiftIso`;
`derivedConeTriangleShiftLiftingIso` identifies the derived cone triangle of a shifted class with
the image of the mapping cone triangle of the shifted complex. `derivedConeTriangleShiftIso` is
the isomorphism descended with `Localization.liftNatIso` along the localization of K-injective
complexes at quasi-isomorphisms. `derivedConeTriangleShiftIso_hom_app_comp` computes it on the
class of a K-injective complex.

For the exchange, `mappingConeTriangleExchange_shift` proves the identity on complexes,
component by component; the third component is checked on the summands of the mapping cone after
cancelling Mathlib's comparison `mappingCone.mapHomologicalComplexIso`.
`mapTriangleExchangeIso_commShift` proves the corresponding identity for the comparison of images
of triangles under `Ls` and `s`, from the shift compatibility of `γs`.
`derivedConeTriangleExchange_shift_app` combines these on the class of a K-injective complex
through the diagram chase `exchange_shift_chase`; `derivedConeTriangleExchange_shift` extends the
identity to all objects with `natTrans_ext_kInjective`, which compares natural transformations out
of the derived category by their values on K-injective complexes.

For the vertices, both sides of `derivedConeTriangleShiftIso_hom₁` are natural transformations;
`natTrans_ext_kInjective` reduces their equality to K-injective complexes, where it follows from
the first component of `derivedConeTriangleShiftIso_hom_app_comp`, the formula for `e` through
`N`, and the shift compatibility of `N` (`vertex_shift_chase`). The second vertex is the same,
with the sign `(-1)^n = 1`.

## Origin

The mapping cone of a morphism of complexes commutes with shifts, up to the sign `(-1)^n` on one
summand (Mathlib's `CochainComplex.mappingCone.shiftIso`); this is the standard compatibility
of cones with translation in the homotopy and derived categories (Verdier's construction of the
triangulated structure). The file applies it to the functorial cones of a natural transformation
of derived functors, computed on K-injective resolutions.
