# The tower of smooth unramified cohomology with constant coefficients

All declarations are in the namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`.

This module assembles the levels of the local analytic CM tower over the
finite-place completion \(F_v\) into a diagram of Hausdorff analytic spaces.
After scalar extension to the completed maximal unramified extension, it
takes their smooth cohomology with constant coefficients. The result is a
presheaf on the sufficiently small CM levels. Elements of a level act
trivially on its value at that level. Its colimit over the levels is a smooth
representation of the finite-adelic points of the unitary similitude group,
with a commuting action of the unramified Galois group
\(\operatorname{Gal}(F_v^{\mathrm{nr}}/F_v)\).

## Setting

The module works in the setting of
`HarrisTaylorCMUnramifiedSmoothCohomology`. It fixes the unitary data `D`, the
CM signature charts `C`, the explicit statements `preservation`, …, `htor`
taken as hypotheses by the represented CM tower, and a proof `q` of
`CMRepresentabilityStatement`. That statement asserts smooth projective
representing schemes (`IsHProjective`) at every small level; this module does
not prove it. It also fixes a finite place `v` of the CM field `F`. `K₀` is
\(F_v\) with the norm `unramifiedBaseNormedField v`, as the complete
ultrametric field `unramifiedBaseAnalyticField v`. The embedding
`unramifiedAnalyticFieldInclusion v` maps it into the completion of the
maximal unramified extension. `UnramifiedGaloisGroup v` is the Galois group of
the maximal unramified algebraic extension of \(F_v\), with its Krull
topology, acting by `unramifiedIsometricGaloisAction v`. The levels are the
objects of `SmallCMLevel D`, compact open subgroups of the opposite group of
the finite-adelic points `D.rationalInvolution.FiniteAdelicPoints`. Its arrows
are transporters.

## The tower of Hausdorff spaces

The diagram of Hausdorff spaces is the existing functor
`cmUnramifiedHausdorffBaseAnalyticTower : SmallCMLevel D ⥤
(hausdorffCompatibleProperty.{0, 0} K₀).FullSubcategory` of
`HarrisTaylorCMUnramifiedSemilinearGSpaceTower`. It is
`cmUnramifiedCompatibleBaseAnalyticTower`, lifted to Hausdorff spaces by
`cmUnramifiedCompatibleBaseAnalyticTower_t2Space`. The property
`hausdorffCompatibleProperty K₀` unfolds to the same Hausdorff test on the
same category as `fixedFieldHausdorffProperty K₀`, which indexes the étale
test sites of the generic presheaf. So the functor is passed to that presheaf
unchanged. This module adds two lemmas about it.

`cmUnramifiedHausdorffBaseAnalyticTower_map_eq_id`: if an endomorphism `a` of a
level `U` is sent by the represented scheme tower `cmSchemeTower` to the
identity, the tower of Hausdorff spaces sends `a` to the identity. The proof follows the
arrow through the constructions of the tower. The represented over-scheme map
is the identity. Hence so is its base change in `cmFieldSeparatedTower` along
`cmFieldExtensionMap` to the finite-place completion. Applying
`localizedAnalytification` gives the identity of
`cmUnramifiedBaseAnalyticTower`. The inverse of the saturation equivalence then
gives the identity of `cmUnramifiedCompatibleBaseAnalyticTower`.

`cmUnramifiedHausdorffBaseAnalyticTower_map_eq_id_of_mem`: if the element of the
transporter `a : U ⟶ U` lies in `U`, the tower sends `a` to the identity. This
combines the previous theorem with `cmSchemeTower_map_eq_id_of_mem` of
`HarrisTaylorCMLevelTransportLaws`.

## Étale transporters

The next declarations take two hypotheses:

- `hEt`: every transporter of `cmSchemeTower` is `Etale`. The theorem
  `cmSchemeTower_map_etale_of_dominantCriterion` of
  `HarrisTaylorCMTransporterEtale` proves this from
  `RelativeDualSchemeExistenceStatement`,
  `RelativeDualSchemeGeometryStatement`, `CMGeometricCoarseRigidity` at every
  small level and `DominantUnramifiedEtaleStatement` (proved in the Library as
  `dominantUnramifiedEtale`).
- `hSmall : StrongEtaleSmallIndexComparisonStatement.{0}` (proved in the
  Library as `SaturatedAtlasPresentation.strongEtaleSmallIndexComparison`).

`cmUnramifiedBaseAnalyticTower_map_etale hEt hSmall a`: the transporter `a` of
`cmUnramifiedBaseAnalyticTower` is `etale`. The statement passes the norm
`unramifiedBaseNormedField v` explicitly, as the module
`HarrisTaylorCMUnramifiedAnalyticTower` does. The proof reads the property of
the object `Over.mk a` of the étale slice `cmFieldAnalyticEtaleLevels` of
`HarrisTaylorCMAnalyticEtaleLevels`.

The presheaf below needs étaleness of the saturations of the arrows of
`cmUnramifiedHausdorffBaseAnalyticTower`. The lemma `etale_lift_saturationInverse_map`
of `Cohomology.SemilinearQuasiEtaleConstantPresheaf` gives it for any field and
any diagram of saturated presentations with étale arrows, lifted to Hausdorff
compatible spaces through the inverse of the saturation equivalence. It is
applied to `cmUnramifiedBaseAnalyticTower` with
`cmUnramifiedBaseAnalyticTower_map_etale` and
`cmUnramifiedCompatibleBaseAnalyticTower_t2Space`. The lemma is stated for a
general field, and the type of étaleness at `K₀` is always taken from it or
from the generic constructions, so that the norm instances agree.

## The cohomology presheaf

The next declarations take in addition

- `hc : CoefficientActionContinuityStatement.{0, 0, 0}` (proved in the Library
  as `coefficientActionContinuityStatement`);
- `hE : GroundFieldExtensionEtaleStatement.{0, 0, 0}` (proved in the Library
  as `SaturatedAtlasPresentation.groundFieldExtensionEtale`);
- `ref`: for every small level `U`, `semilinearCompactLiftSystem` of the action
  at level `U` of `cmUnramifiedSemilinearGSpaceTower` has finite equivariant
  refinements for `varyingFieldTwistedQuasiEtaleTopology`. The theorem
  `coefficientCompactLiftSystem_hasFiniteEquivariantRefinements` of
  `Cohomology.CoefficientSemilinearSmoothCohomology` supplies this at a level
  from `SemilinearCompactQuasiEtaleActionLiftStatement` and
  `SemilinearCompactQuasiEtaleLiftCompatibilityStatement`;
- a commutative ring `R : Type`.

`cmUnramifiedConstantSmoothCohomologyPresheaf d : (SmallCMLevel D)ᵒᵖ ⥤
(ModuleCat.{1} (ULift R) ⥤ SmoothRep.{1, 0, 1} (ULift R) (UnramifiedGaloisGroup v))`
is `coefficientConstantSmoothCohomologyPresheaf` of
`Cohomology.SemilinearQuasiEtaleConstantPresheaf`. It is applied to the
embedding `unramifiedAnalyticFieldInclusion v`, the group
`UnramifiedGaloisGroup v` with its action, and the diagram
`cmUnramifiedHausdorffBaseAnalyticTower`, in degree `d`. At a level `U` it
sends a module `N` to the degree-`d` smooth cohomology of the constant smooth
sheaf of `N` on the scalar extension of the level-`U` space of that diagram. A transporter acts by
`coefficientConstantSmoothCohomologyPullback` along its analytic map. The
scalar extension at `U` is by definition the semilinear Galois space at level
`U` of `cmUnramifiedSemilinearGSpaceTower`, so `ref` is the refinement
hypothesis of the generic presheaf. The ring is replaced by its copy `ULift R`
in universe one, as in `cmUnramifiedSmoothCohomology`.

`cmUnramifiedConstantSmoothCohomologyPresheaf_map_eq_id_of_mem`: if the
element of `a : U ⟶ U` lies in `U`, the presheaf sends `a.op` to the identity.
This is `coefficientConstantSmoothCohomologyPresheaf_map_eq_id` with
`cmUnramifiedHausdorffBaseAnalyticTower_map_eq_id_of_mem`.

## The colimit over the levels

`cmUnramifiedConstantSmoothCohomologyLevels d N : (SmallCMLevel D)ᵒᵖ ⥤
Action (ModuleCat.{1} (ULift R)) (UnramifiedGaloisGroup v)` evaluates the
presheaf at a fixed module `N`. It then forgets that the representations of
the Galois group are smooth, viewing them as modules with an action
(`Rep.RepToAction`).

`cmUnramifiedConstantSmoothCohomologyLevels_isLevelTrivial`: this presheaf is
level-trivial (`IsLevelTrivial` of `RestrictedLevelColimit`). An element of a
level acts by the identity, by the previous theorem.

`cmUnramifiedConstantSmoothCohomologyTowerAction d N : Action
(SmoothRep.{1, 0, 1} (ULift R) D.rationalInvolution.FiniteAdelicPoints)
(UnramifiedGaloisGroup v)` additionally requires `A` to be finite-dimensional
over \(\mathbb Q\). It is `smoothRepActionPullback` of
`RestrictedLevelGaloisColimit` applied to the level-trivial presheaf along
`inverseOppositeHom D.rationalInvolution`, as `towerAction` of
`HarrisTaylorCMSmallLevelGaloisTower` does in universe zero. The underlying
module is the colimit over the small levels. An element `g` of the
finite-adelic points acts through the transporter with element `op g⁻¹`, so
the colimit is a smooth representation of the group itself. The unramified
Galois group acts on the colimit through its action at every level; the
module proves no continuity of that action.

## Scope

The groups are the Library model's smooth cohomology on the twisted
compact-probe site, for an arbitrary commutative ring and module, and the
transition maps are the model's pullback maps. The module does not compare
them with étale cohomology of the Shimura varieties, or with Berkovich's
groups \(H^q(X\{G\}, F)\). The section "The model and the groups of the
source" of `SemilinearQuasiEtaleGlobalComparison.Statement` describes the
comparison such an identification would require. The model uses the Galois
group of the maximal unramified extension, the field over which Harris's
rigid-analytic isomorphism (4.3) is stated. His Proposition 4.4 instead
considers the Shimura varieties after base change to an algebraic closure,
and it asserts equivariance of the spectral sequences under the prime-to-\(p\)
finite-adelic group as the level varies. Harris uses the action of the local
Galois group on the cohomology in §5, printed pp. 312–313, in particular in
(5.5). The module proves no admissibility of the colimit, and it does not
identify the fixed vectors of the colimit with the levels.

## Sources

M. Harris, *Galois properties of cohomological automorphic forms on GL(n)*,
J. Math. Kyoto Univ. 39-2 (1999), 299–318, literature ID
`harris-1999-cohomological-automorphic-forms-525a222c4489ee9d`, §4, printed
pp. 309–310. The Shimura side of the rigid-analytic isomorphism (4.3) is the
Shimura variety \(S(GG, X_{n-1})_{K(N,m)}\) of level \(K(N,m)\), base-changed to
the completed maximal unramified extension \(F^{\mathrm{nr}}\) of \(F_v\). Before
Proposition 4.4, Harris takes the constant étale sheaf of a free
\(\mathcal{O}/\ell^m\mathcal{O}\)-module on that Shimura variety, where
\(\ell\) is a rational prime and \(\mathcal{O}\) is the ring of integers of
\(L_\ell = L \otimes_{\mathbf{Q}} \mathbf{Q}_\ell\) (§3, printed
pp. 306–307). Proposition 4.4 states that the spectral sequences it constructs are
\(GG(\mathbf{A}_f^p)\)-equivariant as \(K(N,m)^p\) varies. This motivates a
presheaf of cohomology groups with constant coefficients over the levels and
its colimit with the action of the finite-adelic points. The present module
builds them on the model, at the full adelic level and for the unramified
Galois group. Identifying them with Harris's groups requires a comparison
between his étale cohomology and the model's smooth cohomology that is
compatible with pullback. In §5, printed pp. 312–313, formula (5.5) uses the
cohomology as a representation of the local Galois group; the module provides
only the unramified Galois action.

M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura
Varieties*, Annals of Mathematics Studies 151 (2001), literature ID
`harris-taylor-2001-geometry-cohomology-simple-shimura`, §III.2, printed
pp. 96–97 (PDF pp. 104–105): the cohomology of the Shimura tower is the
colimit over sufficiently small levels, on which \(G(\mathbf{A}^\infty)\) acts
through the maps between levels related by conjugation.

V. G. Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*
(unfinished manuscript, 1996), literature ID
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`,
§1.2, pp. 3–5: inverse images along morphisms of spaces with operators and
\(H^q(X\{G\}, F)\). Example 1.2.1(ii), pp. 3–4, uses scalar extension to the
completion of an algebraic closure with the Galois action.
