# Lifting the coefficient universe of étale sheaves of modules

The module `Langlands.Geometry.EtaleCoefficientUniverseLift` builds the functor
that moves an étale sheaf of `R`-modules in the Library's universe convention to
the universe convention of the weil-conjectures package. Here schemes lie in
`Scheme.{u}` and `R : Type u`.

- In the Library, `ModuleSheaf X R` is the category of sheaves on
  `X.smallEtaleTopology` with values in `ModuleCat.{u} R`.
- In weil-conjectures, étale sheaves take values in `ModuleCat.{u + 1} Λ` for a
  ring `Λ : Type (u + 1)`, and its pullback `(f)^*[ModuleCat.{u + 1} Λ]` and
  cohomology theorems are stated there.

The construction is internal and asserts no result from the literature. It is
the bridge used in the proof of `SmoothProperModelInertiaStatement`.

## Definitions

- `LiftRing R := ULift.{u + 1} R`, the ring `R` in the universe `u + 1`.
- `coefficientLift R : ModuleCat.{u} R ⥤ ModuleCat.{u + 1} (LiftRing R)` sends a
  module `M` to `ULift M`, on which `ULift R` acts through `R`. It is Mathlib's
  `ModuleCat.uliftFunctor` followed by restriction of scalars along the ring
  isomorphism `ULift.ringEquiv : ULift R ≃+* R`.
- `coefficientLiftForgetIso`: on underlying types the coefficient lift is the
  universe lift `CategoryTheory.uliftFunctor`.
- `restrictScalarsLiftEquivalence`: restriction of scalars along
  `ULift.ringEquiv` is an equivalence (Mathlib's
  `restrictScalarsEquivalenceOfRingEquiv`).
- `sheafLift R X := sheafCompose X.smallEtaleTopology (coefficientLift R)`, the
  functor from `Sheaf X.smallEtaleTopology (ModuleCat.{u} R)` to
  `Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} (LiftRing R))` that applies the
  coefficient lift to every module of sections.
- `sheafLiftCompSheafToPresheafIso`: on underlying presheaves the lift is
  post-composition with `coefficientLift R`.

## Properties

- `coefficientLift_preservesFiniteLimits` and
  `coefficientLift_preservesFiniteColimits`: `ModuleCat.uliftFunctor` is exact,
  and restriction of scalars along a ring isomorphism is an equivalence, so it
  preserves all limits and colimits.
- `isSheaf_comp_coefficientLift` and the instance
  `hasSheafCompose_coefficientLift`: on any site `C : Type (u + 1)` with
  morphisms in `Type u`, the coefficient lift of a sheaf is a sheaf. The proof
  uses Mathlib's `Presheaf.isSheaf_of_isSheaf_comp`. Being a sheaf may be tested
  after the forgetful functor of `ModuleCat.{u + 1}`, which reflects limits.
  After forgetting, the presheaf is the universe lift of a sheaf of types, a
  sheaf because `uliftFunctor` preserves limits.
- Instances on `sheafLift R X`:
  - additive, full and faithful: it is so after `sheafToPresheaf`, as
    post-composition with the faithful and full functor `coefficientLift R`;
  - preserves finite limits: they are computed on presheaves, and
    `sheafToPresheaf` reflects them;
  - preserves epimorphisms: epimorphisms of sheaves of modules are the locally
    surjective morphisms (`Sheaf.isLocallySurjective_iff_epi'`), and the image
    sieve of a lifted section is the image sieve of the original section;
  - preserves homology and finite colimits: it preserves kernels and
    epimorphisms.

So `sheafLift R X` is an exact, fully faithful functor of abelian categories.
[EtaleCoefficientUniverseLiftInjective](EtaleCoefficientUniverseLiftInjective.md)
shows that it preserves injective objects, and
[EtaleCoefficientUniverseLiftInverseImage](EtaleCoefficientUniverseLiftInverseImage.md)
that it carries the Library's inverse image to the pullback of weil-conjectures.
