# Injective sheaves become acyclic on a separable algebraic base change

`Langlands.Cohomology.EtaleBaseChangeFiniteLevel.baseChangeInjectiveAcyclic`
proves `BaseChangeInjectiveAcyclicStatement` at universe `u`. For a separable
algebraic extension `L / K`, a quasi-compact quasi-separated morphism
`f : X ⟶ Spec K`, and an injective sheaf `I` of `R`-modules on the small
étale site of `X`, it gives
`IsZero ((cohomology X_L R (q + 1)).obj ((inverseImage π R).obj I))`
for every `q : ℕ`. Here `R : Type u` is a commutative ring, `X_L` is
`geometricScheme f`, and `π` is `geometricProjection f`.

The proof uses the fixed-sheaf continuity argument of SGA 4, Exposé VII,
Corollaire 5.8 (printed p. 362, PDF p. 364, registered source
`sga4-1972-tome2-verdier-v-original-scan`). It uses the abelian vanishing form
of étale cohomology continuity,
`AlgebraicGeometry.Etale.isZero_rightDerived_sectionsFunctor_upperStar_of_isLimit_addCommGrpCat`,
in `WeilConjectures.AlgebraicGeometry.Sites.CohomologyContinuity` (registered
source `formal-arithmetic-geometry-weil-conjectures-a25955c`). Its proof
represents each cohomology class at some stage of the cofiltered system,
where the class vanishes.

## Proof

1. `FiniteIntermediateField.isLimitOverCone` presents `Spec L` over `Spec K`
   as the limit of `Spec E` over all finite intermediate fields `E`.
   Pulling back along `f` and forgetting to schemes preserves the limit.
   `pullbackSymmetry` identifies the vertex with the chosen `X_L` and
   transports the cone to one over `X` whose structure map is `π`.
2. Separability descends to `E / K`. This extension is formally étale and,
   being finite over a field, is finitely presented. Thus
   `Spec E ⟶ Spec K` is étale and its base change `u_E : X_E ⟶ X` is étale.
   Each projection `u_E` is affine since it is a base change of a morphism
   of affine schemes. A transition map is affine by `IsAffineHom.of_comp`,
   since its composite with the affine projection from its target to `X`
   is the affine projection from its source to `X`. The projections to
   `Spec E` and `Spec L` are base changes of `f`, so the levels and the
   limit are quasi-compact and quasi-separated.
3. The instance `inverseImage_etale_preservesInjectives` gives that
   `u_E^* I` is injective. Its module cohomology in degree `q + 1` vanishes
   by `Functor.isZero_rightDerived_obj_injective_succ`.
   The helper `isZero_cohomology_iff_isZero_rightDerived` uses
   `etaleModuleAbelianCohomology` and
   `Sheaf.subsingleton_H_iff_isZero_rightDerived` to transfer vanishing
   between module and abelian cohomology. The isomorphism
   `moduleLiftInverseImageIso` identifies the lifted underlying abelian
   sheaf of `u_E^* I` with the abelian pullback of `moduleLiftSheaf I`.
4. Abelian continuity gives vanishing for the pullback of
   `moduleLiftSheaf I` along `π`. The same two comparisons transfer it
   to the module cohomology of `π^* I`.
