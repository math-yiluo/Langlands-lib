# Étale restriction of the local analytic CM coefficients

## Setting

Fix the normalized Harris CM datum: a central simple unitary datum `D` over the CM extension $F/E$, an imaginary quadratic field $L$ with a homomorphism $L\to F$ and a complex embedding of $L$, and signature charts `C` for the resulting CM section. The CM declarations of this module take as explicit hypotheses the statements on which the CM moduli problem is built, namely `pullbackTensorComparisonIsIsoStatement`, `PullbackTensorCompositionStatement`, `PullbackTensorUnitCoherenceStatement`, `ExplicitPullbackTensorAssociativityStatement`, `TensorMonoidalLeftUnitorComparisonStatement`, `PullbackTensorSymmetryStatement`, `PicardZeroPullbackStatement`, `MumfordBundlePicardZeroStatement`, `PicardZeroUniversalBaseChangeStatement`, `DualAbelianBaseChangeNaturalityStatement`, `PolarizationBaseChangeStatement`, `RelativeFiniteWeilTransitionStatement`, `Global.RationalProfiniteIntegerAdeleComparison` and `TorsionFiniteEtaleStatement`.

They are conditional in addition on a proof `q` of `CMRepresentabilityStatement`, which says that the moduli functor of every small CM level is representable over $F$; this module does not prove it. The scheme tower `cmSchemeTower` consists of the schemes $S_U$ chosen by `q` with their transporter maps. Let $k$ be a complete nontrivially normed ultrametric field with an $F$-algebra structure. `cmFieldSeparatedTower` is the tower of base changes $S_{U,k}$, as separated schemes locally of finite type over $k$, and `cmFieldProjection` is the natural transformation formed by the projections $S_{U,k}\to S_U$. The analytic étale inverse image takes a proof `hSmall` of `StrongEtaleSmallIndexComparisonStatement`; the Library theorem `SaturatedAtlasPresentation.strongEtaleSmallIndexComparison` supplies one. Fields and schemes lie in universe zero, and $R$ is a commutative ring in universe zero.

## Étaleness after base change

For a morphism $k\colon V\to U$ of small CM levels, `cmFieldSchemeTower_map_etale` states that if the transporter $S_V\to S_U$ is étale, then so is the transporter $S_{V,k}\to S_{U,k}$. The projection square of the two levels is Cartesian (`cmFieldSchemeTower_map_isPullback`), and étale morphisms are stable under base change. The étaleness hypothesis on $S_V\to S_U$ holds for every transporter by the Library theorem `cmSchemeTower_map_etale_of_dominantCriterion`, applied with the theorems `relativeDualSchemeExistence`, `relativeDualSchemeGeometry`, `cmSmallLevelRigidity` and `DominantUnramifiedEtaleProof.dominantUnramifiedEtale`.

## The restriction comparison

`cmFieldAnalyticCoefficientPullback` sends an étale sheaf of modules in `ModuleCat.{0} R` on $S_U$ to a sheaf of modules in `ModuleCat.{1} R` on the analytic étale site of the analytification of $S_{U,k}$. It pulls back along the projection, lifts the module universe, and applies the analytic étale inverse image. For an étale transporter $S_V\to S_U$, `cmFieldAnalyticCoefficientRestrictionIso` is a natural isomorphism between two functors from sheaves on $S_U$ to sheaves on the analytic level of $V$:

- the analytic coefficient pullback at $U$ followed by `analytifiedEtaleRestriction` along the analytified étale transporter $S_{V,k}\to S_{U,k}$;
- the algebraic étale restriction `EtalePullback.restriction` along $S_V\to S_U$ followed by the analytic coefficient pullback at $V$.

It is the horizontal pasting of three natural isomorphisms of functor squares. The first is `inverseImageRestrictionSquare` for algebraic inverse image along the projections and restriction along the transporters, in the commuting square given by naturality of `cmFieldProjection`. The second is `restrictionSheafComposeIso`, by which the module universe lift commutes with restriction. The third is `analyticEtaleSheafRestrictionIso`, by which the analytic étale inverse image commutes with restriction.

Since the comparison is natural in the sheaf, it applies in particular to each term and each transition map of a coefficient diagram on $S_U$.

## Identity and composition laws

- `cmFieldAnalyticCoefficientRestrictionIso_id_of_eq` applies to a self-transporter of a level whose original scheme map and map in the separated category over the local field both equal identities. It takes the étaleness of the original map. The two equalities identify the algebraic and analytified restriction functors with the identities, and the same coefficient-square identity applies to the transported restrictions.
- `cmFieldAnalyticCoefficientRestrictionIso_id`: on an identity arrow of levels, the comparison composed with the image of the canonical identity restriction isomorphism of $S_U$ (`restrictionCongr` with `restrictionId`) equals the canonical identity isomorphism of analytified restriction (`analytifiedEtaleRestrictionCongr` with `analytifiedEtaleRestrictionId`).
- `cmFieldAnalyticCoefficientRestrictionIso_comp`: for étale transporters along $W\to V\to U$, the comparison for $V\to U$, restricted to the level of $W$ and followed by the comparison for $W\to V$ and the image of the algebraic composition isomorphism (`restrictionComp` with `restrictionCongr`), equals the analytic composition isomorphism (`analytifiedEtaleRestrictionComp` with `analytifiedEtaleRestrictionCongr`) followed by the comparison for $W\to U$.

The proofs use the identity and composition laws of each of the three squares together with an interchange law for whiskering a horizontal pasting of functor squares. The identity and composition equations of the scheme tower and of its base change transport these laws to the actual level maps.

## Sources

The levels and their transporter maps are those of Harris and Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties* (2001), §III.1, pp. 90–91, where representability is a theorem for the fixed datum and here is the hypothesis `CMRepresentabilityStatement`. The local analytic setting of the coefficients is Harris, *Galois properties of cohomological automorphic forms on GL(n)* (1999), §4, pp. 308–309. The analytic étale site and the inverse image of étale sheaves under analytification follow Berkovich, *Étale cohomology for non-Archimedean analytic spaces* (1993), §4.1, p. 82; the compatibility of these inverse images with étale restriction is functoriality of inverse images.
