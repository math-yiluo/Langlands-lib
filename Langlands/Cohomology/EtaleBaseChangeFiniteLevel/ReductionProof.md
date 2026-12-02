# Proof of the reduction of finite-level descent to degree zero and acyclicity

The module `Langlands.Cohomology.EtaleBaseChangeFiniteLevel.ReductionProof`
proves `BaseChangeCohomologyFiniteLevelReductionStatement` of
`Langlands.Cohomology.EtaleBaseChangeFiniteLevel.ReductionStatement` as the
theorem `baseChangeCohomologyFiniteLevelReduction`, for every choice of its
binders and at its universe parameters `u`, `wL` and `wR`. The statement is
the implication

```text
BaseChangeSectionsFiniteLevelStatement →
  BaseChangeInjectiveAcyclicStatement →
    BaseChangeCohomologyFiniteLevelStatement
```

for a separable extension `L / K`, a quasi-compact quasi-separated
`f : X ⟶ Spec K` and a commutative ring `R`. Notation as in the module
`Statement`: `π : X_L ⟶ X`, `u_E : X_E ⟶ X`, `p_E : X_L ⟶ X_E`, and
`levelCoefficientIso f R E A : p_E^* u_E^* A ≅ π^* A`. The module uses
`Langlands.Geometry.EtaleDerivedResolutionLift` for the computation of
cohomology pullback on resolutions.

## Auxiliary declarations

- `etale_levelProjection`: for an intermediate field `E` finite over `K`,
  `u_E` is étale. `E / K` is finite separable (`Algebra.IsSeparable` passes to
  the subfield), hence formally étale and of finite presentation, so
  `Spec E ⟶ Spec K` is étale (`RingHom.etale_algebraMap` and
  `HasRingHomProperty.Spec_iff`); `u_E` is its base change along `f`.
- `levelCoefficientNatTrans`: the natural transformation
  `u_E^* ⋙ p_E^* ⟶ π^*` whose component at `A` is
  `(levelCoefficientIso f R E A).hom` (`levelCoefficientNatTrans_app`).
- `levelSectionsMap f R E K`: for a complex `K` of sheaves on `X`, the cochain
  map `Γ(X_E, u_E^* K) ⟶ Γ(X_L, π^* K)` given by section pullback along `p_E`
  followed by the sections of `levelCoefficientNatTrans`. By
  `levelSectionsMap_f`, its component in degree `n` is
  `sectionsPullbackWithCoefficients (levelMap f E) R (levelCoefficientIso f R E (K.X n)).hom`,
  the map appearing in `BaseChangeSectionsFiniteLevelStatement`.
- `levelCohomologyPullback_resolution`: let `u_E` be étale, `I` an injective
  resolution of `A`, `I''` an injective resolution of `π^* A` and
  `μ : π^*(I^•) ⟶ I''^•` a cochain map compatible with the augmentations.
  Then the inverse of Mathlib's identification of `H^d(X_E, u_E^* A)` with
  the homology of `Γ(X_E, u_E^* I^•)` (for the injective resolution
  `DerivedComparison.mapInjectiveResolution u_E^* I`), followed by
  `cohomologyPullbackWithCoefficients (levelMap f E) R d (levelCoefficientIso f R E A).hom`,
  equals `homologyMap (levelSectionsMap f R E I^•) d` followed by
  `AcyclicResolution.comparison (sections X_L R) I'' μ d`.

### Proof of `levelCohomologyPullback_resolution`

Write `J = mapInjectiveResolution u_E^* I`. Choose an injective resolution
`I'` of `p_E^* u_E^* A` and the lift `lam : p_E^*(J^•) ⟶ I'^•` of the identity
given by `AcyclicResolution.lift` (the augmentation of `p_E^*(J^•)` is a
quasi-isomorphism because inverse image is exact). The theorem
`cohomologyPullback_resolutionLift` of `EtaleDerivedResolutionLift`, applied to
`p_E`, `J`, `I'` and `lam`, computes the cohomology pullback as the homology of
section pullback on `J^•` followed by the comparison map of `lam`. The
coefficient map `(cohomology X_L R d).map (levelCoefficientIso f R E A).hom`
is then moved past the comparison maps by
`AcyclicResolution.comparison_naturality`, along the cochain map
`t : p_E^* u_E^*(I^•) ⟶ π^*(I^•)` with components
`levelCoefficientNatTrans`; its compatibility with the augmentations follows
from naturality of `levelCoefficientNatTrans` at `I.ι.f 0` and
`DerivedComparison.mapInjectiveResolution_ι_f_zero`. Composing the homology
maps of section pullback and of `Γ(X_L, t)` gives
`homologyMap (levelSectionsMap f R E I^•) d`.

## Proof of the main theorem

Given the two inputs `hS` and `hV`, a sheaf `A`, a degree `d` and a class
`c ∈ H^d(X_L, π^* A)`:

1. Let `I` be the chosen injective resolution of `A`. The inverse image
   `π^*(I^•)` is a resolution of `π^* A` (its augmentation `η` is a
   quasi-isomorphism by exactness of `π^*`). Let `I''` be the chosen injective
   resolution of `π^* A` and `μ = AcyclicResolution.lift η (𝟙 _) I''.ι`, so
   `η ≫ μ = I''.ι` (`AcyclicResolution.comp_lift_id`). The terms of
   `π^*(I^•)` are acyclic for sections on `X_L` by `hV`, so the theorem
   `acyclicResolutionComparisonStatement` (module
   `Langlands.Cohomology.AcyclicResolution.ComparisonProof`) makes
   `AcyclicResolution.comparison (sections X_L R) I'' μ d` an isomorphism.
2. Since `homologyπ` is an epimorphism, hence surjective in `ModuleCat R`
   (`ModuleCat.epi_iff_surjective`), the element `(comparison)⁻¹ c` of the
   homology of
   `Γ(X_L, π^* I^•)` is the class `homologyπ w` of a cycle `w`. Its image
   `z = iCycles w ∈ Γ(X_L, π^* I^d)` satisfies `(π^* ∂)(z) = 0` for the
   differential `∂ = I.cocomplex.d d (d + 1)` (`HomologicalComplex.iCycles_d`).
3. `hS` applied to `∂` and `z` gives an intermediate field `E` finite over `K`
   and `s_E ∈ Γ(X_E, u_E^* I^d)` with `(u_E^* ∂)(s_E) = 0` whose image under
   `levelSectionsMap` in degree `d` is `z`. By `etale_levelProjection`, `u_E`
   is étale; the cohomology of `X_E` uses
   `HasDerivedCategory.standard`, as in the statement.
4. The vanishing of `(u_E^* ∂)(s_E)` makes `s_E` a cycle `ζ` of
   `Γ(X_E, u_E^* I^•)` in degree `d` (`HomologicalComplex.liftCycles` applied
   to `LinearMap.toSpanSingleton R _ s_E`, evaluated at `1`). The witness is
   `c_E`, the image of `homologyπ ζ` under the inverse of the identification
   of `H^d(X_E, u_E^* A)` with the homology of `Γ(X_E, u_E^* I^•)`.
5. By `levelCohomologyPullback_resolution`, the image of `c_E` is
   `comparison (homologyMap (levelSectionsMap f R E I^•) d (homologyπ ζ))`.
   Naturality of `homologyπ` (`HomologicalComplex.homologyπ_naturality`) turns
   the inner term into `homologyπ (cyclesMap (levelSectionsMap f R E I^•) d ζ)`,
   and `cyclesMap … ζ = w` because both have image `z` under the monomorphism
   `iCycles` (`HomologicalComplex.cyclesMap_i`, `levelSectionsMap_f` and the
   equation from `hS`). Hence the image of `c_E` is
   `comparison ((comparison)⁻¹ c) = c`.

## Provenance

The proof computes cohomology by acyclic resolutions as in `ReductionStatement`.
The pages for the two premises derive them from SGA 4, Exposé VII, Corollaire 5.8
(`sga4-1972-tome2-verdier-v-original-scan`, printed p.362, PDF p.364).
The identification of pullback on cohomology with the map induced on cocycles is
`levelCohomologyPullback_resolution`, built from
`cohomologyPullback_resolutionLift`.

## Checks

`lean_check` of `Langlands.Geometry.EtaleDerivedResolutionLift` and
`Langlands.Cohomology.EtaleBaseChangeFiniteLevel.ReductionProof` compiles both
modules without errors or warnings. The theorem
`baseChangeCohomologyFiniteLevelReduction` has universe parameters `u`, `wL`
and `wR` and uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.
