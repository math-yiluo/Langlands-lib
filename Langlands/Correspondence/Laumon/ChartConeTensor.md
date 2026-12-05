# Twists of the cone triangles of specialization on a strict chart

Let `f : X ⟶ Spec A` be a chart over a strict trait (`traitNearbyModel ι f`),
with the inclusion `i` of the special fibre and the projection `j` from the
geometric generic fibre into the total space, and let `Λ` be a condensed
commutative coefficient ring. The cone triangles of specialization
`chartConeTriangle Λ f` (module
`Langlands.Correspondence.Laumon.ChartSpecializationCone`) are the derived
cone triangles `T` of the whiskered unit `i^* ⟶ i^* j_* j^*` of the
adjunction `j^* ⊣ j_*` of pullback and pushforward of sheaves of
`Λ`-modules. Their first vertex is `Li^*` (`chartConeTriangleπ₁Iso`), and,
when `j` is weakly étale (hypothesis
`StrictTraitGenericPointsWeaklyEtaleStatement`), their second vertex is the
nearby cycles functor `Li^* Rj_* Lj^*` (`chartConeTriangleπ₂Iso`); their
cone is the vanishing cycles complex. This follows the nearby cycles term and
the specialization triangle of SGA 7 XIII (2.1.2.3)–(2.1.2.4), printed
pp. 99–100; Laumon (*Transformation de Fourier, constantes d'équations
fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987)) uses these
vanishing cycles for the local Fourier transforms in (2.4.2), printed p. 162.

The comparison of these triangles with twists by complexes `W` on the total
space is the generic comparison of the module
`Langlands.CategoryTheory.DerivedUnitConeTensor` for `i^*`, `j^* ⊣ j_*`:

* `chartConeTensorHom Λ f : T(K) ⊗ Li^* W ⟶ T(K ⊗ W)`, a morphism of
  triangles natural in `K` and `W` (`DerivedTensorCone.unitConeTensorHom`;
  the source is the image of `T(K)` under the triangulated functor
  `- ⊗ Li^* W`).
* `chartConeTensorHom_hom₁`: under `chartConeTriangleπ₁Iso`, the first
  component is the tensorator `Li^* K ⊗ Li^* W ⟶ Li^* (K ⊗ W)` of the derived
  pullback.
* `chartConeTensorHom_hom₂` (for weakly étale `j`): under
  `chartConeTriangleπ₂Iso`, the second component is the tensorator
  `Li^* (Rj_* Lj^* K) ⊗ Li^* W ⟶ Li^* (Rj_* Lj^* K ⊗ W)`, followed by `Li^*`
  of the projection morphism `Rj_* Lj^* K ⊗ W ⟶ Rj_* (Lj^* K ⊗ Lj^* W)` of
  the derived adjunction `Lj^* ⊣ Rj_*` (`Adjunction.derivedAdjunction` of
  `upperStarLowerStarAdjunction Λ j`) and of `Rj_*` of the tensorator of
  `Lj^*`.

## Proof

Both component results are the generic `unitConeTensorHom_hom₁` and
`unitConeTensorHom_hom₂` with the following inputs:

* `Li` and `Lj` are the derived pullbacks `L(i)^*` and `L(j)^*`. The
  isomorphisms `asIso (leftDerivedFunctorCounit)` package their left-derived
  counits `Qh ⋙ L(g)^* ⟶ (g^*).mapHomotopyCategory ⋙ Qh` as the computation
  isomorphisms on complexes, as in `chartConeTriangleπ₁Iso` and
  `chartConeTriangleπ₂Iso`; the vertex identifications use their inverse maps,
  from the levelwise values to the derived ones, with the right-derived unit
  of `j_*` for the nearby vertex.
* The compatibilities `hi` and `hj` of the derived tensorators with the
  tensorators of `i^*` and `j^*` on complexes are
  `DerivedTensorCone.objQIso_tensor_of_laxSquare` (module
  `Langlands.CategoryTheory.DerivedTensoratorOnComplexes`) applied to the
  lax square `leftDerivedUpperStarTensor_laxSquare` of weil-conjectures.
* The counit compatibility `hε` of `Lj^* ⊣ Rj_*` is
  `counitCompat_derivedAdjunction` (module
  `Langlands.CategoryTheory.DerivedFactorRealization`).
* For weakly étale `j`, the pullback `j^*` preserves K-injective complexes
  (`preservesKInjectiveComplexes_upperStar`, with
  `weaklyEtale_traitNearbyModel_j`).

## Instances

The generic modules state their results for the monoidal structure
`DerivedCategory.instMonoidalCategory` of the derived category of a
Grothendieck abelian monoidal category; on the derived category of
`Λ`-modules on a scheme `T` this is `derivedTensorMonoidal Λ T`.
weil-conjectures states the monoidal structure of the derived pullback,
`monoidal_leftDerivedUpperStar`, for its monoidal structure
`Mod.derivedMonoidalCategory`. The two monoidal structures agree after
unfolding definitions, but instance search does not unfold them, so it does
not find the monoidal structure of `L(f)^*` for `derivedTensorMonoidal`.
The definition `derivedTensorMonoidalUpperStar Λ f` restates
`monoidal_leftDerivedUpperStar Λ f` with the type that uses
`derivedTensorMonoidal`, and the module makes it a local instance. The
module also removes the instance
`ModuleRingedComparison.internalPullMonoidal` of the underived pullback: with
it, instance search finds a monoidal structure of `f^*` that is not the
structure `monoidal_upperStar` used by
`leftDerivedUpperStarTensor_laxSquare`.
