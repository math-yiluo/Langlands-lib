# Sections of the algebraization as sections of the analytic algebra

For an algebraic atlas `G` of a finite locally free analytic algebra `A` on
the complex points of a smooth proper complex scheme `R`, this module maps
the sections of `G.algebraization` over the preimage of any open `W` of
`R.left` to the sections of `A` over the complex locus of `W`. It does the
same for the base change of the algebraization to an open subscheme of `R`.

## The analytic algebra as a sheaf on the scheme

- `analyticDirectImage A` is the direct image of `A` along
  `complexPointToScheme R` (from the module `ComplexModuleAnalytification`),
  the continuous map from the complex points of `R` to the underlying space
  of `R.left` that sends a point to the image of the closed point. The
  preimage of an open `W` under that map is `complexZariskiOpen R W`
  (`complexPointToScheme_preimage`). So `analyticDirectImage A` is a sheaf
  on `R.left` with sections `A(complexZariskiOpen R W)` over `W`
  (`analyticDirectImage_obj`).

## Open immersions in pullback squares

Let `q i j p` form a pullback square with `j` an open immersion.

- `isOpenImmersion_of_isPullback`: `i` is an open immersion.
- `preimage_preimage_image_of_isPullback`: `i⁻¹ p⁻¹ (j U) = q⁻¹ U`.
- `preimage_image_subset_range_of_isPullback`: `p⁻¹ (j U)` lies in the range
  of `i`.
- `isIso_appLE_of_isPullback`: the map from the sections of `B` over
  `p⁻¹ (j U)` to the sections of `Y` over `q⁻¹ U` is an isomorphism.

## The section map

- `algebraizationDirectImage` is the direct image of the structure sheaf of
  the algebraization to `R.left`.
- `affineSectionMap`: on affine opens, `sectionsIso` followed by the
  inclusion of the algebraic sections into `A` is a natural transformation.
- `sectionMap` extends it to all opens of `R.left`. The affine opens form a
  dense subsite and the target is a sheaf, so
  `Functor.IsCoverDense.sheafHom` applies. `sectionMapApp W` is its
  component at `W`. `sectionMapApp_naturality` records its compatibility
  with restriction, and `sectionMapApp_affine` recovers `affineSectionMap`
  on affine opens.
- `squareSectionMap h U`: for a pullback square
  `h : IsPullback q i j G.algebraizationHom` with `j : X ⟶ R.left` an open
  immersion, this map sends sections of `Y` over `q⁻¹ U` to sections of `A`
  over `complexZariskiOpen R (j U)`. It is the inverse of the isomorphism of
  `isIso_appLE_of_isPullback`, followed by `sectionMapApp (j U)`.
  `squareSectionMap_restrict` gives its compatibility with restriction,
  which is the field `sectionMap_restrict` of `FiniteGAGAComparison`.

## Sources

In the proof of SGA 1, Exposé XII, Théorème 4.4, the comparison between the
algebraic and the analytic algebra is the canonical map `F(U) → F^an(U^an)`
from the analytification of the algebraic sheaf of algebras `F`. Here it is
the inclusion of the algebraic sections into `A` on affine opens, extended
to all opens by the sheaf property of `A`.
