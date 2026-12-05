# The tower of completed geometric smooth cohomology with constant coefficients

All declarations are in the namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`.

This module takes the local analytic CM tower over the finite-place completion
\(F_v\), with the norm extending the \(p\)-adic norm, as a diagram of Hausdorff
analytic spaces. It extends scalars to the completed algebraic closure of
\(F_v\), with the action of the absolute Galois group of \(F_v\), and takes
smooth cohomology with constant coefficients. The result is a presheaf on the
sufficiently small CM levels. Elements of a level act trivially on its value
at that level. Its colimit over the levels is a smooth representation of the
finite-adelic points of the unitary similitude group, with a commuting action
of the absolute Galois group of \(F_v\).

## Setting

The module works in the setting of `HarrisTaylorCMCompletedGeometricAnalyticTower`.
It fixes the unitary data `D`, the CM signature charts `C`, the explicit
statements `preservation`, …, `htor` taken as hypotheses by the represented CM
tower, and a proof `q` of `CMRepresentabilityStatement`. That statement asserts
smooth projective representing schemes (`IsHProjective`) at every small level;
this module does not prove it. It also fixes a finite place `v` of the CM
field `F`, with residue characteristic `residuePrime v`. `K₀` is
`cmCompletionSpectralField v`: the completion `Global.FiniteCompletion F v`
with the spectral norm `cmCompletionSpectralNorm v` extending the
\(p\)-adic norm, as a complete ultrametric field. The group is
`Field.absoluteGaloisGroup (Global.FiniteCompletion F v)` with its Krull
topology. The levels are the objects of `SmallCMLevel D`, compact open
subgroups of the opposite group of the finite-adelic points
`D.rationalInvolution.FiniteAdelicPoints`. Its arrows are transporters.

The Library constructs three functors on `SmallCMLevel D` in that setting:

- `cmCompletionSpectralAnalyticTower`, the base change of the represented
  schemes to \(F_v\), analytified with the spectral norm, as saturated
  presentations;
- `cmCompletionSpectralHausdorffTower`, the same levels in the compatible
  Hausdorff analytic category `(fixedFieldHausdorffProperty K₀).FullSubcategory`,
  through the inverse of the saturation equivalence;
- `cmCompletedGeometricAnalyticTower`, the composite of the Hausdorff tower
  with `completedGaloisSemilinearExtension` for \(F_v\): the scalar extension
  to the completed algebraic closure with its continuous semilinear Galois
  action, a functor to `SemilinearGSpace`.

## Level elements act by the identity

`cmCompletionSpectralHausdorffTower_map_eq_id`: if an endomorphism `a` of a
level `U` is sent by the represented scheme tower `cmSchemeTower` to the
identity, the Hausdorff tower sends `a` to the identity. The proof follows the
arrow through the constructions. The represented over-scheme map is the
identity. Hence so is its base change in `cmFieldSeparatedTower` along
`cmFieldExtensionMap` to the finite-place completion. Its analytification in
`cmCompletionSpectralAnalyticTower` and its image under the inverse of the
saturation equivalence are then identities, and so is the lift to Hausdorff
spaces.

`cmCompletionSpectralHausdorffTower_map_eq_id_of_mem`: if the element of the
transporter `a : U ⟶ U` lies in `U`, the Hausdorff tower sends `a` to the
identity. This combines the previous theorem with
`cmSchemeTower_map_eq_id_of_mem` of `HarrisTaylorCMLevelTransportLaws`.

`cmCompletedGeometricAnalyticTower_forget_map_eq_id`: under the hypothesis of
the first theorem, the underlying arrow
`SemilinearGSpace.forget.map ((cmCompletedGeometricAnalyticTower …).map a)` is
the identity.

## Étale transporters and quasi-étale transfer

The next declarations take the hypothesis `hEt`: every transporter of
`cmSchemeTower` is `Etale`. The theorem
`cmSchemeTower_map_etale_of_dominantCriterion` of
`HarrisTaylorCMTransporterEtale` proves this from
`RelativeDualSchemeExistenceStatement`, `RelativeDualSchemeGeometryStatement`,
`CMGeometricCoarseRigidity` at every small level and
`DominantUnramifiedEtaleStatement` (proved in the Library as
`dominantUnramifiedEtale`).

`cmCompletionSpectralAnalyticTower_map_etale hEt a`: the transporter `a` of
`cmCompletionSpectralAnalyticTower` is `etale`. The statement passes the
spectral norm and the ultrametric and completeness proofs of
`cmCompletionSpectralField v` explicitly. The proof reads the property of the
object `Over.mk a` of the étale slice `cmFieldAnalyticEtaleLevels` of
`HarrisTaylorCMAnalyticEtaleLevels`, at the field \(F_v\) with the spectral
norm. The slice requires `StrongEtaleSmallIndexComparisonStatement`, which is
discharged by the Library theorem
`SaturatedAtlasPresentation.strongEtaleSmallIndexComparison`.

`cmCompletedGeometricAnalyticTower_map_quasiEtaleTransfer hEt a`: the
underlying arrow of the image of `a` in `cmCompletedGeometricAnalyticTower`
satisfies `QuasiEtaleTransfer`. The lemma `etale_lift_saturationInverse_map`
of `Cohomology.SemilinearQuasiEtaleConstantPresheaf`, applied to
`cmCompletionSpectralAnalyticTower` with the previous theorem, shows that the
saturations of the arrows of the Hausdorff tower are étale.
`quasiEtaleTransfer_completedGaloisSemilinearExtension_map` of
`Geometry.Analytic.CompletedGaloisQuasiEtaleTransfer` then applies, with
`SaturatedAtlasPresentation.groundFieldExtensionEtale` for its hypothesis on
change of ground field. The field instances are passed explicitly as those of
`cmCompletionSpectralField v`, the norm on \(\mathbb Q_p\)-algebras as
`(padicField v).canonicalNormedAlgebra` and finiteness as `padicFinite v`, the
instances from which the Library defines `cmCompletedGeometricAnalyticTower`.

## The cohomology presheaf

The next declarations take in addition

- `ref`: for every small level `U`, `semilinearCompactLiftSystem` of the action
  at level `U` of `cmCompletedGeometricAnalyticTower` has finite equivariant
  refinements for `varyingFieldTwistedQuasiEtaleTopology`. The theorem
  `completedGaloisCompactLiftSystem_hasFiniteEquivariantRefinements` of
  `Cohomology.CompletedGaloisSmoothCohomology` supplies this at a level from
  `SemilinearCompactQuasiEtaleActionLiftStatement` and
  `SemilinearCompactQuasiEtaleLiftCompatibilityStatement`. The same hypothesis
  is the instance argument of `cmCompletedGeometricSmoothCohomology` at one
  level;
- a commutative ring `R : Type`.

`cmCompletedConstantSmoothCohomologyPresheaf d : (SmallCMLevel D)ᵒᵖ ⥤
(ModuleCat.{1} (ULift R) ⥤ SmoothRep.{1, 0, 1} (ULift R) (Field.absoluteGaloisGroup (Global.FiniteCompletion F v)))`
is `semilinearConstantSmoothCohomologyPresheaf` of
`Cohomology.SemilinearQuasiEtaleConstantPresheaf`, applied to
`cmCompletedGeometricAnalyticTower` with the quasi-étale transfer of its
arrows, `ref` and the degree `d`. At a level `U` it sends a module `N` to the
degree-`d` smooth cohomology of the constant smooth sheaf of `N` on the
completed geometric space of level `U`, with the action of the absolute Galois
group. A transporter acts by `constantSmoothCohomologyPullback` along the
underlying arrow of its image in the completed tower. The ring is replaced by
its copy `ULift R` in universe one, as in `cmCompletedGeometricSmoothCohomology`.

`cmCompletedConstantSmoothCohomologyPresheaf_map_eq_id_of_mem`: if the element
of `a : U ⟶ U` lies in `U`, the presheaf sends `a.op` to the identity. This is
`semilinearConstantSmoothCohomologyPresheaf_map_eq_id` with
`cmCompletedGeometricAnalyticTower_forget_map_eq_id` and
`cmSchemeTower_map_eq_id_of_mem`.

## The colimit over the levels

`cmCompletedConstantSmoothCohomologyLevels d N : (SmallCMLevel D)ᵒᵖ ⥤
Action (ModuleCat.{1} (ULift R)) (Field.absoluteGaloisGroup (Global.FiniteCompletion F v))`
evaluates the presheaf at a fixed module `N`. It then forgets that the
representations of the Galois group are smooth, viewing them as modules with an
action (`Rep.RepToAction`).

`cmCompletedConstantSmoothCohomologyLevels_isLevelTrivial`: this presheaf is
level-trivial (`IsLevelTrivial` of `RestrictedLevelColimit`). An element of a
level acts by the identity, by the previous theorem.

`cmCompletedConstantSmoothCohomologyTowerAction d N : Action
(SmoothRep.{1, 0, 1} (ULift R) D.rationalInvolution.FiniteAdelicPoints)
(Field.absoluteGaloisGroup (Global.FiniteCompletion F v))` additionally
requires `A` to be finite-dimensional over \(\mathbb Q\). It is
`smoothRepActionPullback` of `RestrictedLevelGaloisColimit` applied to the
level-trivial presheaf along `inverseOppositeHom D.rationalInvolution`. The
underlying module is the colimit over the small levels. An element `g` of the
finite-adelic points acts through the transporter with element `op g⁻¹`, so
the colimit is a smooth representation of the group itself. The absolute
Galois group acts on the colimit through its action at every level; the module
proves no continuity of that action.

## Scope

The groups are the Library model's smooth cohomology on the twisted
compact-probe site of the completed scalar extension, for an arbitrary
commutative ring and module, and the transition maps are the model's pullback
maps. The module does not compare them with étale cohomology of the geometric
fibres of the Shimura varieties, or with Berkovich's groups
\(H^q(X\{G\}, F)\). The section "The model and the groups of the source" of
`SemilinearQuasiEtaleGlobalComparison.Statement` describes the comparison such
an identification would require. The module proves no admissibility of the
colimit, and it does not identify the fixed vectors of the colimit with the
levels.

## Sources

M. Harris, *Galois properties of cohomological automorphic forms on GL(n)*,
J. Math. Kyoto Univ. 39-2 (1999), 299–318, literature ID
`harris-1999-cohomological-automorphic-forms-525a222c4489ee9d`, §4, printed
pp. 309–310. Before Proposition 4.4, Harris takes the constant étale sheaf of
a free \(\mathcal{O}/\ell^m\mathcal{O}\)-module on the Shimura variety of level
\(K(N,m)\), where \(\ell\) is a rational prime and \(\mathcal{O}\) is the ring of
integers of \(L_\ell = L \otimes_{\mathbf{Q}} \mathbf{Q}_\ell\) (§3, printed
pp. 306–307). Proposition 4.4 takes the cohomology of that variety over an
algebraic closure \(\bar F\), following the field conventions of Harris (1997),
and states that the spectral sequences it constructs are
\(GG(\mathbf{A}_f^p)\)-equivariant as \(K(N,m)^p\) varies. This motivates a
presheaf of cohomology groups with constant coefficients over the levels, with
the Galois action, and its colimit with the action of the finite-adelic
points. The present module builds them on the model, at the full adelic level
and over the completed algebraic closure of \(F_v\). Identifying them with
Harris's groups requires a comparison between his étale cohomology and the
model's smooth cohomology that is compatible with pullback.

M. Harris, *Supercuspidal representations in the cohomology of Drinfel'd upper
half spaces; elaboration of Carayol's program*, Invent. Math. 129 (1997),
75–119, literature ID `harris-1997-drinfeld-cohomology`, §2, printed
pp. 89–90 (PDF pp. 15–16): the completed maximal unramified extension
\(F^{\mathrm{nr}}\) and \(\bar F\) as an algebraic closure of
\(F^{\mathrm{nr}}\).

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
