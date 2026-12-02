# The coefficient universe lift commutes with inverse image

The module `Langlands.Geometry.EtaleCoefficientUniverseLiftInverseImage` proves
that the lift `sheafLift R` of
[EtaleCoefficientUniverseLift](EtaleCoefficientUniverseLift.md) intertwines two
inverse images along `f : Z ⟶ X`:

- the Library's `EtaleInverseImage.inverseImage f R`, on sheaves of `R`-modules
  in the universe `u`, and
- the pullback `(f)^*[ModuleCat.{u + 1} (LiftRing R)]` of the weil-conjectures
  package, on sheaves of `ULift R`-modules in the universe `u + 1`.

The result is `inverseImageLiftUpperStarIso`. It is internal and asserts no
result from the literature.

## Strategy

The Library defines `inverseImage f R` in three steps:

1. restriction to the affine étale site of `X` (Mathlib's
   `Scheme.AffineEtale.sheafEquiv`);
2. left Kan extension along the base change functor `affineSiteMap f`;
3. sheafification.

The module runs the same construction in the universe `u + 1` (`liftInverseImage`)
and compares in two stages.

- The lift commutes with each of the three steps, which gives
  `inverseImageLiftIso : inverseImage f R ⋙ sheafLift R Z ≅ sheafLift R X ⋙ liftInverseImage R f`.
  Restriction to the affine site commutes with the lift on the nose. Left Kan
  extension commutes with it by Mathlib's `Functor.lanCompIsoOfPreserves`, since
  the lift preserves the colimits that compute the Kan extension. Sheafification
  commutes with it by Mathlib's `sheafComposeNatIso`, since the lift preserves
  sheafification.
- `liftInverseImage R f` is left adjoint to the direct image
  `(f)_*[ModuleCat.{u + 1} (LiftRing R)]` (`liftInverseImageAdjunction`). So is
  `(f)^*` (`Etale.upperStarLowerStarAdjunction`). Uniqueness of adjoints gives
  `liftInverseImageIsoUpperStar`.

## Declarations

- `coefficientLiftForget₂Iso`: after forgetting module structures the lift is
  the universe lift of abelian groups.
- `coefficientLift_preservesColimitsOfSize`: the lift preserves colimits indexed
  by categories in `Type u`. Forgetting to abelian groups preserves and reflects
  them (`ModuleCat.forget₂CoinduceAdj` gives a right adjoint), and the universe
  lift of abelian groups preserves them.
- `coefficientLift_preservesColimitsOfShape_of_essentiallySmall`: the same for
  essentially `u`-small index categories.
- `preservesSheafification_coefficientLift`: the lift preserves the morphisms
  inverted by sheafification on `X.smallEtaleTopology`. These are the locally
  bijective morphisms (`GrothendieckTopology.W_iff_isLocallyBijective`). Equalizer
  sieves and image sieves of lifted sections are those of the original sections.
- `affineSiteMap_hasPointwiseLeftKanExtension_lift`,
  `coefficientLift_preservesLeftKanExtensions`: the costructured-arrow
  categories indexing the Kan extension along `affineSiteMap f` are essentially
  `u`-small (`HasColimitsOfShape.of_essentiallySmall`), so the Kan extensions
  exist in the universe `u + 1` and the lift preserves them.
- `hasLimitsOfShape_structuredArrow_affineEtaleSpec` and
  `affineSheafEquivLift`: the affine étale site is a dense subsite, so sheaves of
  `ULift R`-modules on it and on the small étale site are equivalent
  (Mathlib's `Functor.IsDenseSubsite.sheafEquiv`).
- `liftInverseImage R f`: restriction to the affine site followed by Mathlib's
  `Functor.sheafPullbackConstruction.sheafPullback` along `affineSiteMap f`. This is the Library's `inverseImage` construction with
  values in `ModuleCat.{u + 1} (LiftRing R)`.
- `liftDirectImageFromAffineIso`, `liftInverseImageAdjunction`: the adjunction
  `liftInverseImage R f ⊣ (f)_*`, composed from the equivalence with the affine
  site and Mathlib's `sheafAdjunctionContinuous`.
- `liftInverseImageIsoUpperStar`: `liftInverseImage R f ≅ (f)^*`.
- `inverseImageLiftIso` and `inverseImageLiftUpperStarIso`:
  `inverseImage f R ⋙ sheafLift R Z ≅ sheafLift R X ⋙ (f)^*[ModuleCat.{u + 1} (LiftRing R)]`.
