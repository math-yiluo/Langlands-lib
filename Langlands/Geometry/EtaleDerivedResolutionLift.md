# Geometric cohomology pullback computed by a lift of resolutions

The module `Langlands.Geometry.EtaleDerivedResolutionLift` computes the
geometric cohomology pullback `cohomologyPullback g R q` of
`Langlands.Geometry.EtaleDerivedGlobalPullback` on a class represented with an
injective resolution, for an arbitrary morphism of schemes `g : Z ⟶ Y`. The
inverse image `g^* = inverseImage g R` of the given resolution need not be
injective: it is compared with an arbitrary injective resolution of the
inverse image through a cochain map compatible with the augmentations. This
generalizes `sheafDerivedPullback_resolution` of
`Langlands.Geometry.EtaleDerivedResolutionComparison`, which needs `g` étale
and uses the mapped resolution itself as the target resolution.

All declarations are in the namespace
`Langlands.Geometry.EtaleDerivedGlobalPullback`. Schemes, the commutative
ring `R` and the module carriers lie in universe `u`. The derived categories
of module sheaves on `Y` and `Z` have morphism universes `wY` and `wZ`, and
that of `R`-modules has `wR`. There are no further hypotheses on `g`.

## Data

Fix a sheaf of `R`-modules `B` on the small étale site of `Y`, an injective
resolution `J` of `B`, an injective resolution `I'` of `g^* B`, and a
cochain map

```text
lam : g^*(J^•) ⟶ I'^•
```

(of complexes indexed by `ℕ`) satisfying `hlam`: the inverse image of the
augmentation of `J`, `AcyclicResolution.mapResolutionAugmentation g^* J.ι`,
followed by `lam` equals the augmentation `I'.ι`. Such a lift always exists
when `g^*(J^•)` is a resolution of `g^* B`, for instance as
`AcyclicResolution.lift`, but the results hold for every such `lam`.

## Main result

`cohomologyPullback_resolutionLift` proves, for every `q : ℕ`,

```text
(J.isoRightDerivedObj (sections Y R) q).inv ≫ (cohomologyPullback g R q).app B =
  homologyMap (Γ-pullback on J^•) q ≫ AcyclicResolution.comparison (sections Z R) I' lam q
```

where `Γ-pullback on J^•` is the cochain map
`Γ(Y, J^•) ⟶ Γ(Z, g^* J^•)` with components `(sectionsPullback g R).app (J.X n)`.
In words: on the class of a cocycle of `Γ(Y, J^•)`, the cohomology pullback is
the class of its section pullback in `Γ(Z, g^* J^•)`, carried into
`H^q(Z, g^* B)` by the comparison map of `lam` (the homology map of
`Γ(Z, lam)` followed by Mathlib's identification of `R^q Γ_Z (g^* B)` with
the homology of `Γ(Z, I'^•)`).

## Auxiliary results

- `mapExtendIso_inv_f_comp_extendXIso_hom`: for an additive functor `F` and a
  complex `K` extended along an embedding of complex shapes, in a degree coming
  from the original complex the inverse of `mapExtendIso F K e` composed with
  the identification of the extended term is `F` applied to the corresponding
  identification for `K`.
- `imageHomologyIso_extendMap`: a map `Ψ` between the images
  `F(I^•)` and `G(I'^•)` of two injective resolutions, extended by zero and
  localized in the bounded-below derived category, induces `homologyMap Ψ q`
  under the identifications `imageHomologyIso` (Library module
  `Langlands.Geometry.EtaleDerivedSectionsPlus`).
- `resolutionLiftPlus`: the extension of `lam` to a map of bounded-below
  integer-indexed complexes `g^*(resolutionPlus J) ⟶ resolutionPlus I'`,
  through `mapExtendIso`.
- `resolutionLiftPlus_augmentation`: under `hlam`, the inverse image of the
  singleton-to-resolution map of `J` followed by `resolutionLiftPlus` is the
  inverse-image singleton comparison `inverseImageSingleComplexIso` followed by
  the singleton-to-resolution map of `I'`. The proof reduces to degree `0`
  with `HomologicalComplex.from_single_hom_ext`.
- `resolutionLiftSquare`: the cochain map `Γ(Y, J^•) ⟶ Γ(Z, I'^•)`, section
  pullback on `J^•` followed by `Γ(Z, lam)`.
- `sectionsComplexPullback_resolutionLift`: on bounded-below complexes, the
  termwise section pullback `sectionsComplexPullback g R` at `resolutionPlus J`,
  followed by the sections of `resolutionLiftPlus` and the section-extension
  comparison `imageResolutionComparison` on `Z`, equals the comparison on `Y`
  followed by the extension of `resolutionLiftSquare`. The proof identifies
  the underlying complexes by `sectionsComplexPullback_app_f` and uses the
  naturality laws `extendMapIso_hom_app` and `extendMapIso_hom_naturality`
  of extension by zero.
- `plusSingleIso_resolutionLift`: the derived inverse image of the
  singleton-to-resolution isomorphism of `J`, the localization factor
  `plusFactors` and the localized `resolutionLiftPlus` compose to the derived
  singleton comparison `plusSingleIso g R 0` followed by the
  singleton-to-resolution isomorphism of `I'`. It follows from
  `resolutionLiftPlus_augmentation`, naturality of `plusFactors`,
  `singleIsoOfResolution_hom_eq_localized_augmentation` and
  `plusSingleIso_hom_eq`.
- `sheafDerivedPullback_resolutionLift`: the sheaf-derived pullback
  `sheafDerivedPullback g R` at `B`, followed by the identification
  `imageResolutionIso` for `I'`, equals the identification for `J` followed
  by the localized extension of `resolutionLiftSquare`.

## Proof of the derived square

`sheafDerivedPullback_resolutionLift` moves the singleton-to-resolution
isomorphism of `J` through the derived pullback `derivedPullback g R` by
naturality and replaces the singleton comparison by
`plusSingleIso_resolutionLift`. After cancelling the right-derived section
unit at `resolutionPlus J`, the normalization `derivedPullback_normalization`
of `Langlands.Geometry.EtaleDerivedGlobalNormalization` and naturality of the
section unit on `Z` for `resolutionLiftPlus` reduce the equation to
`sectionsComplexPullback_resolutionLift`. The unit components at the
resolutions of injective resolutions are isomorphisms, which permits the
cancellations; the unit at the singleton complex of `B` is not used.

`cohomologyPullback_resolutionLift` unfolds `cohomologyPullback` into the
homology of `sheafDerivedPullback` between the identifications
`homologyNatIso` (evaluated on `J` and `I'` by `homologyNatIso_hom_app`),
expresses them through `imageHomologyIso` with `imageHomologyIso_comp`,
applies `sheafDerivedPullback_resolutionLift`, and converts the localized
extension of `resolutionLiftSquare` into its homology map with
`imageHomologyIso_extendMap`. The result is the homology map of
`resolutionLiftSquare` followed by Mathlib's inverse identification for `I'`,
which is the stated composite by the definition of
`AcyclicResolution.comparison`.

## Provenance

The module is an internal categorical specialization of the Library's
constructions of geometric inverse image, derived pullback, extension by zero
and comparison of acyclic resolutions. It asserts no external literature
theorem. Mathematically it is the standard description of a map induced on
right derived functors by a cochain map between resolutions, here made precise
for the Library's construction of pullback on étale cohomology through derived
categories.

## Checks

`lean_check` compiles the module without errors or warnings. The declarations
use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
