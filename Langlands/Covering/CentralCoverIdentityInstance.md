# The linear statements as identity-covering instances

The module `Langlands.Covering.CentralCoverIdentityInstance` specializes the covering
statements of `Langlands.Covering.CentralCoverEisensteinStatements` to the identity covering
`MonoidHom.id (AdelicGroupPoints F G)`, with the inclusion of `G(F)` as the rational lift and
the inclusions of the adelic unipotent radicals as unipotent lifts. It derives each linear
statement of `Langlands.Global` (Bernstein–Lapid, Theorem 2.3 (1), (3), (4), (6)) from its
covering form. Two comparisons of definitions enter, stated here as
`IdentityCoverSmoothnessStatement` and `IdentityCoverFrechetStatement`. They contain no
continuation, functional equation, root-hyperplane or growth conclusion about Eisenstein
series. They say only that, for the identity covering, the covering definitions (archimedean
slices near each point) and the linear definitions (global archimedean slices) give the same
functions and the same Fréchet spaces. This file states the two comparisons and does not
prove them. All declarations are in the namespace `Langlands.Covering.CentralCover`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*, Cambridge
  University Press, 1995, registered as `moeglin-waldspurger-1995-hypotheses-notation`: I.1.1,
  printed p.2, the finite central coverings of `G(𝔸)`. The identity of `G(𝔸)`, with trivial
  kernel, satisfies this definition.
- The same book, registered as `moeglin-waldspurger-1995-spectral-decomposition`, chapter file
  `05.2_pp_18_40_Automorphic_forms_growth_constant_terms.pdf`: I.2.5 (printed p.26), smooth
  functions; I.2.17 (printed p.37), automorphic forms on `U(𝔸)M(k) \ G`. MW give one
  definition for `G(𝔸)` and for its coverings.
- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
  Math. Soc. 37 (2024), registered as `bernstein-lapid-2024-meromorphic-continuation-eisenstein`:
  §7.1, journal pp.210–211, the Fréchet spaces of uniform moderate growth; §3.1, p.192,
  meromorphic functions with values in a locally convex space; Theorem 2.3, p.191.

## Proved facts about the identity covering

- `isFiniteCentralCovering_id`: `IsFiniteCentralCovering (MonoidHom.id (AdelicGroupPoints F G))`.
  The kernel is trivial, and the identity is a covering map by
  `Langlands.LocallyConstantCovering.isCoveringMap_id`.
- `isRationalLift_subtype`: `(rationalSubgroup F G).subtype` is a rational lift.
- `isUnipotentLift_subtype Nu`: for every subgroup `Nu` of `G(𝔸)`, `Nu.subtype` is a lift in
  the sense of `IsUnipotentLift`. It is used for `parabolicUnipotentImage F p iU`.
- `range_rationalSubgroup_subtype`: the subgroup `σ(G(F))` of the identity covering is
  `rationalSubgroup F G`.
- `isFiniteLevelSubgroup_map_ofFinite` and `isOpen_comap_ofFinite`: the finite-level
  subgroups of the identity covering are the images of the open subgroups of `G(𝔸_f)` under
  `ofFinite`. The first maps an open `L ≤ G(𝔸_f)` to a finite-level subgroup. The second
  shows that the preimage under `ofFinite` of a finite-level subgroup is open: it contains
  the preimage of a neighbourhood of the identity, by continuity of `ofFinite` and
  `infinite (ofFinite b) = 1`.
- `isInfiniteSubgroupFinite_id_iff`: finiteness under the preimage of `Kinf` in the identity
  covering is `IsInfiniteSubgroupFiniteFunction F G Kinf`. The two families of right
  translates are the same set of functions.

The Eisenstein series, the intertwining operators and the parabolic subgroups of the identity
covering are the linear ones: `eisensteinSeries_id`, `intertwiningOperator_id` and
`parabolicCoverSubgroup_subtype` in `Langlands.Covering.CentralCoverEisensteinSeries`.

## The two comparison statements

- `IdentityCoverSmoothnessStatement`: for every `φ : AdelicGroupPoints F G → ℂ`,
  `IsSmoothFunction (MonoidHom.id _) φ ∧ IsCenterFinite hsmooth hcalc (MonoidHom.id _) φ` holds
  if and only if
  `IsAdelicSmoothFunction F G φ ∧ IsCenterFiniteFunction F G hsmooth hcalc φ` holds.
  The covering side asks for plot-smooth archimedean slices near every point and for an ideal
  of finite codimension of the center that kills every such slice at the identity. The linear
  side asks for plot-smooth global slices `a ↦ φ(a, b)` and an ideal that kills them. Both
  are MW's definitions (I.2.5, I.2.17) for `G(𝔸)`. They agree because plot-smoothness and the
  enveloping-algebra action are invariant under left translation and local. The Library
  proves left-translation invariance (`Langlands.GroupScheme.IsPlotSmooth.leftTranslate`,
  `Langlands.Global.InfiniteAdelicGroupPoints.plotSmoothDifferential_leftTranslation`, and for
  the whole enveloping algebra
  `Langlands.Automorphic.GroupSchemeFunctions.plotSmoothEnvelopingAction_leftTranslation`). The locality in the archimedean point is the
  remaining content of the comparison.
- `IdentityCoverFrechetStatement`: for every finite-level subgroup `L` of the identity
  covering, there is a continuous linear equivalence `Φ` from the covering Fréchet space
  `UniformGrowthFrechetSpace hsmooth hcalc rho (MonoidHom.id _) (rationalSubgroup F G).subtype hN hrho R L`
  onto the linear space
  `Langlands.Automorphic.GroupSchemeFunctions.UniformGrowthFrechetSpace F G rho hsmooth hcalc hN hrho R (L.comap (ofFinite F G).toMonoidHom)`,
  with the same underlying function on `G(𝔸)` (`toFun (Φ f) = toFun f`). Both spaces carry the
  topology of the weighted derivatives `(a f)(g) ‖g‖^{-R}` of BL §7.1. The covering space
  takes the derivatives of chosen archimedean slices at the identity, the linear space those
  of the global slices. By the same locality the two derivatives coincide.
- `IdentityCoverComparisonStatement`: the conjunction of the two.

`isCoverAutomorphicFunctionOn_id_iff` proves from `IdentityCoverSmoothnessStatement` that
`IsCoverAutomorphicFunctionOn hsmooth hcalc (MonoidHom.id _) Γ Kinf rho φ` is equivalent to the
linear `IsAutomorphicFunctionOn F G hsmooth hcalc Γ Kinf rho φ`. Left invariance and moderate
growth are the same conditions for the identity covering, and `Kinf`-finiteness is
`isInfiniteSubgroupFinite_id_iff`.

## The linear statements as instances

Each theorem below takes the covering statement at the universes `.{u, u}` and specializes it
to the identity covering: `E = AdelicGroupPoints F G`, `π = MonoidHom.id _`,
`σ = (rationalSubgroup F G).subtype`, `jU = (parabolicUnipotentImage F p iU).subtype` (and
`jV = (parabolicUnipotentImage F q iV).subtype`). It discharges the covering hypotheses with the
proved facts above and translates the automorphy hypotheses and conclusions with
`isCoverAutomorphicFunctionOn_id_iff`. The Eisenstein series and intertwining operators agree
by definition.

- `eisensteinMeromorphicContinuationStatement_of_cover`: from `IdentityCoverSmoothnessStatement`,
  `IdentityCoverFrechetStatement` and `CoverEisensteinMeromorphicContinuationStatement.{u, u}`,
  the linear `EisensteinMeromorphicContinuationStatement`. The covering gives a finite-level
  subgroup `L` and a meromorphic family `f` in the covering Fréchet space. The linear witness
  is the open subgroup `L.comap (ofFinite F G).toMonoidHom` and the family `Φ ∘ f`, which is
  meromorphic by `Langlands.Analysis.Meromorphic.IsMeromorphicOn.continuousLinearMap_comp`
  (Bernstein–Lapid §3.1: a continuous linear map preserves meromorphy) and has the same underlying
  functions.
- `intertwiningMeromorphicContinuationStatement_of_cover`: the linear
  `IntertwiningMeromorphicContinuationStatement` from `IdentityCoverSmoothnessStatement` and the
  covering statement.
- `eisensteinFunctionalEquationStatement_of_cover`: the linear
  `EisensteinFunctionalEquationStatement` from `IdentityCoverSmoothnessStatement` and the
  covering statement.
- `intertwiningRootHyperplaneStatement_of_cover` and
  `eisensteinRootHyperplaneStatement_of_cover`: the linear `IntertwiningRootHyperplaneStatement`
  and `EisensteinRootHyperplaneStatement` from `IdentityCoverSmoothnessStatement` and the
  covering statements.
- `linearEisensteinStatements_of_cover`: from the two comparisons and
  `CoverEisensteinTheoremStatement.{u, u}`, the conjunction of
  `EisensteinMeromorphicContinuationStatement`, `IntertwiningMeromorphicContinuationStatement`,
  `EisensteinFunctionalEquationStatement` and `RootHyperplaneSingularitiesStatement`.

Of the five individual theorems only the first uses `IdentityCoverFrechetStatement`; the other
four need the comparison of automorphic functions alone. `linearEisensteinStatements_of_cover`
uses both comparisons, through the first.
