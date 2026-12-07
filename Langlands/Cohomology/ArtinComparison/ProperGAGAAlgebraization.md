# The algebraization of an analytic algebra with an algebraic atlas

Let `G : AlgebraicAlgebraAtlas s` be an algebraic atlas of a finite locally
free analytic algebra on the complex points of a smooth complex scheme `R`
(`ProperGAGAFrameCoordinates`). This module glues the spectra of the
algebraic sections over affine opens (`ProperGAGAAlgebraicSections`) into a
scheme `G.algebraization` over `R.left`. It proves that the structure
morphism is finite and flat, and identifies its sections over the preimage
of an affine open with the algebraic sections.

## Coordinates over an open of the atlas

- `affineOpen a` is the open `opens a` of the atlas, as an object of the
  small affine Zariski site of `R.left`.
- `coordinateMap a` sends a family of regular functions on `opens a` to the
  algebraic section with these coefficients in `frame a`. It is additive and
  linear over the regular functions (`coordinateMap_add`,
  `coordinateMap_smul`). It is bijective (`coordinateMap_bijective`), by
  uniqueness of coordinates (`combination_injective`) and the definition of
  algebraic sections.
- `finite_flat_affineScalar`: hence over `opens a` the algebraic sections
  form a finite free module over the regular functions, with basis the frame.
  So the structure map is finite and flat.

## Gluing

Assume moreover that `R` is proper.

- `glueData` is the relative gluing datum
  `Scheme.AffineZariskiSite.relativeGluingData` of the functor
  `affineSections` over the affine Zariski site. It needs
  `coequifibered_affineScalar`: on basic opens, the algebraic sections
  localize.
- `algebraization` is the glued scheme, with open cover
  `algebraizationCover` by the spectra of the algebraic sections over affine
  opens. `coverMap U` is the open immersion of `Spec (affineSections U)`, and
  `algebraizationHom` is the structure morphism to `R.left`.
- `ι_algebraizationHom`: on `Spec (affineSections U)` the structure morphism
  is the spectrum of `affineScalar` followed by `U → R.left`.
  `algebraizationHom_preimage`: the preimage of `U` is the image of
  `coverMap U`. `algebraizationCover_f_eq` relates the cover maps for
  `U ≤ V`.
- `of_restrict_affineOpen`: a property of morphisms that respects
  isomorphisms holds for the restriction of `algebraizationHom` over `U` if
  it holds for `Spec.map (affineScalar U)`.
- The instances `IsFinite G.algebraizationHom` and `Flat G.algebraizationHom`
  follow from `finite_flat_affineScalar` over the opens of the atlas, which
  cover `R.left`. Both properties are local on the target.

## Sections over affine opens

- `sectionsIso U` identifies the sections of the algebraization over the
  preimage of an affine open `U` with `affineSections U`, through
  `coverMap U` and `Scheme.ΓSpecIso`. `sectionsIso_hom` writes this as an
  `appLE` map, and `sectionsIso_naturality` gives its compatibility with
  restriction.

## Sources

This is the algebraization of a finite locally free analytic algebra in the
proof of SGA 1, Exposé XII, Théorème 4.4: by GAGA it comes from a locally
free algebraic sheaf of algebras `F`, and the algebraization is the relative
spectrum of `F`. Here the relative spectrum is built by gluing the spectra
of `F(U)` over the affine opens `U`.
