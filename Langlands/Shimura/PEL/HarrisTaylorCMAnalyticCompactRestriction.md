# Compactly supported restriction along the analytic CM levels

## Setting

Fix the normalized Harris CM datum: a central simple unitary datum `D` over the CM extension $F/E$, an imaginary quadratic field $L$ with a homomorphism $L\to F$ and a complex embedding of $L$, and signature charts `C` for the resulting CM section. Every declaration of this module except the general lemma `cmChosenPointProjection_surjective` takes as explicit hypotheses the statements on which the CM moduli problem is built, namely `pullbackTensorComparisonIsIsoStatement`, `PullbackTensorCompositionStatement`, `PullbackTensorUnitCoherenceStatement`, `ExplicitPullbackTensorAssociativityStatement`, `TensorMonoidalLeftUnitorComparisonStatement`, `PullbackTensorSymmetryStatement`, `PicardZeroPullbackStatement`, `MumfordBundlePicardZeroStatement`, `PicardZeroUniversalBaseChangeStatement`, `DualAbelianBaseChangeNaturalityStatement`, `PolarizationBaseChangeStatement`, `RelativeFiniteWeilTransitionStatement`, `Global.RationalProfiniteIntegerAdeleComparison` and `TorsionFiniteEtaleStatement`.

These declarations are conditional in addition on a proof `q` of `CMRepresentabilityStatement`, which says that at every small CM level the CM moduli presheaf is represented by a smooth $F$-scheme with a closed immersion into projective space (`IsHProjective`); this module does not prove it. The scheme tower `cmSchemeTower` consists of the schemes $S_U$ chosen by `q` with their transporter maps. Let $k$ be a complete nontrivially normed ultrametric field with an $F$-algebra structure. `cmFieldSeparatedTower` is the tower of base changes $S_{U,k}$, as separated schemes locally of finite type over $k$, and the analytic level $X_{U,k}^{\mathrm{an}}$ is the object at $U$ of `cmFieldAnalyticTower`, the localized analytification of $S_{U,k}$. The analytic étale inverse image and the analytification of étale maps take a proof `hSmall` of `StrongEtaleSmallIndexComparisonStatement`; the Library theorem `SaturatedAtlasPresentation.strongEtaleSmallIndexComparison` supplies one. The input fields, the scheme data and the analytic atlas indices lie in universe zero; the geometric point fields chosen by `chooseCommonPointField` have their carriers in universe one, and $R$ is a commutative ring in universe zero.

The hypotheses on a transporter $S_V\to S_U$ are explicit and differ between the declarations. The properness lemma `cmFieldAnalyticTower_map_isProper` assumes only its finiteness (`hFinite`). The lifted coefficient restriction comparison `cmFieldAnalyticLiftedCoefficientRestrictionIso` and its laws assume only étaleness of the transporters involved. The compactly supported complex map `cmFieldAnalyticCompactComplexRestriction` and its laws assume both étaleness and finiteness of the transporters involved; the composition laws take these hypotheses separately for the two transporters and for their composite. For every transporter of `cmSchemeTower`, the Library theorems `cmSchemeTower_map_etale_of_dominantCriterion` and `cmSchemeTower_map_isFinite_of_dominantCriterion`, applied with `relativeDualSchemeExistence`, `relativeDualSchemeGeometry`, `cmSmallLevelRigidity` and `DominantUnramifiedEtaleProof.dominantUnramifiedEtale`, supply both.

## Properness of finite level maps

`cmFieldAnalyticTower_map_isProper`: if the transporter $S_V\to S_U$ is finite, then the underlying continuous map $X_{V,k}^{\mathrm{an}}\to X_{U,k}^{\mathrm{an}}$ is proper. Finiteness passes to $S_{V,k}\to S_{U,k}$ because the projection square of the two levels is Cartesian (`cmFieldSchemeTower_map_isPullback`) and finite morphisms are stable under base change. The underlying map of the localized analytification is the topological analytification of that scheme map, which is proper by `isProperMap_analytification_of_finite`.

## Restriction of the lifted coefficients

`cmFieldAnalyticCoefficientPullback` sends an étale sheaf of $R$-modules on $S_U$ to a sheaf in `ModuleCat.{1} R` on the analytic étale site of $X_{U,k}^{\mathrm{an}}$, and `etaleCoefficientULift` restricts scalars along the canonical ring isomorphism `ULift R` $\cong R$; their composite is the lifted analytic coefficient pullback at $U$.

- `cmFieldAnalyticLiftedCoefficientRestrictionIso`: for an étale transporter $S_V\to S_U$, the lifted pullback at $U$ followed by analytic étale restriction along $X_{V,k}^{\mathrm{an}}\to X_{U,k}^{\mathrm{an}}$ is naturally isomorphic to algebraic étale restriction (`EtalePullback.restriction`) along $S_V\to S_U$ followed by the lifted pullback at $V$. It pastes the comparison `cmFieldAnalyticCoefficientRestrictionIso` of the module `HarrisTaylorCMAnalyticCoefficientRestriction` with `EtaleSite.restrictionSheafComposeIso`, by which restriction of scalars commutes with restriction.
- `cmFieldAnalyticLiftedCoefficientRestrictionIso_id_of_eq` takes an étale self-transporter whose original and base-changed scheme maps are identities, with the second equality in the separated category over the local field. Analytification takes the second equality to the identity of the analytic level map. The identity law before the scalar lift and the restriction law for the lift give the canonical identity comparison in the lifted coefficients.
- `cmFieldAnalyticLiftedCoefficientRestrictionIso_id` and `cmFieldAnalyticLiftedCoefficientRestrictionIso_comp` are its identity and composition laws with respect to the canonical identity and composition isomorphisms of restriction (`restrictionCongr`, `restrictionId`, `restrictionComp` on the scheme side, `EtaleSite.restrictionId` and `EtaleSite.restrictionComp` on the analytic side). They combine the corresponding laws of `cmFieldAnalyticCoefficientRestrictionIso` with those of `EtaleSite.restrictionSheafComposeIso`.

## Restriction of compactly supported complexes

Assume that `ModuleCat.{1} (ULift R)` has a derived category in some universe $w$ (an instance argument `HasDerivedCategory`). At each level the compactly supported complexes `etaleCompactComplex` take supports in the points with values in the field chosen by `chooseCommonPointField` for that level, with the geometric point axioms `EtaleSite.geometricPointStatement`. `cmChosenPointProjection_surjective` does not involve the CM data: for a complete ultrametric normed field in universe zero and any localized analytic space over it in `LocalizedCategory.{0, 0, 0}`, every point of the space is the image of a point with values in its chosen field. Every analytic level is Hausdorff (`cmFieldAnalyticLevel_t2Space`).

`cmFieldAnalyticCompactComplexRestriction` takes an étale and finite transporter $S_V\to S_U$, inverse diagrams $M$ on $S_U$ and $N$ on $S_V$ indexed by $\mathbb N^{\mathrm{op}}$ of étale sheaves of $R$-modules, and a natural transformation $\alpha$ from the restriction of $M$ along $S_V\to S_U$ to $N$. It returns a natural transformation between the inverse diagrams of bounded-below complexes `cmFieldAnalyticCompactComplexOf` of $M$ at $U$ and of $N$ at $V$. At each index it is the composite of

1. the derived proper restriction `etaleCompactComplexRestriction` along the proper étale map $X_{V,k}^{\mathrm{an}}\to X_{U,k}^{\mathrm{an}}$, applied to the lifted analytic pullback of $M$;
2. the image under the compactly supported complex at $V$ of `cmFieldAnalyticLiftedCoefficientRestrictionIso`;
3. the image of $\alpha$ under the lifted analytic pullback at $V$ and the compactly supported complex at $V$.

The definition supplies `etaleCompactComplexRestriction` and the lifted
coefficient comparison directly to `CoefficientDiagramRestriction.map`.
The helper takes `cmFieldAnalyticCoefficientPullback`,
`etaleCoefficientULift`, and `etaleCompactComplex` as the three functors at
each level and forms the composite by whiskering.

## Identity and composition laws

- `cmFieldAnalyticCompactComplexRestriction_id_of_eq` applies to a self-transporter whose original and base-changed scheme maps are identities as above. With the canonical identity-restriction comparison on the coefficients, the map is the identity of the inverse diagram of compact complexes. The proof uses the lifted comparison and proper pullback identity in `CoefficientDiagramRestriction.map_id`.
- `cmFieldAnalyticCompactComplexRestriction_id`: for the identity transporter of $U$ and the coefficient map given by the canonical identity restriction isomorphism (`restrictionCongr` with `restrictionId`), the map is the identity of the inverse diagram of complexes of $M$.
- `cmFieldAnalyticCompactComplexRestriction_comp`: for étale and finite transporters along $W\to V\to U$, coefficient maps $\alpha$ for $V\to U$ and $\beta$ for $W\to V$, and a coefficient map $\gamma$ for the composite such that the canonical composition isomorphism of restriction (`restrictionComp` with `restrictionCongr`) followed by $\gamma$ equals the restriction of $\alpha$ followed by $\beta$, the map for $(V\to U,\alpha)$ followed by the map for $(W\to V,\beta)$ equals the map for $(W\to U,\gamma)$.

The proofs specialize `CoefficientDiagramRestriction.map_id` and
`CoefficientDiagramRestriction.map_comp` to the canonical restriction
comparisons on the scheme and analytic sides. The output comparison laws
are `etaleCompactComplexRestriction_id_of_eq` and
`etaleCompactComplexRestriction_comp_of_eq` of the module
`AnalyticEtaleDerivedProperRestrictionLaws`. The coefficient comparison
laws are `cmFieldAnalyticLiftedCoefficientRestrictionIso_id` and
`cmFieldAnalyticLiftedCoefficientRestrictionIso_comp`.

## Sources

The levels and their transporter maps are those of Harris and Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties* (2001), §III.1, pp. 90–91, where representability is a theorem for the fixed datum and here is the hypothesis `CMRepresentabilityStatement`. The coefficient systems arise from the stable lattices and their reductions in Harris, *Galois properties of cohomological automorphic forms on GL(n)* (1999), §3, pp. 307–308, and the descended inverse system in §4, p. 311. The properness of finite maps uses the forward implications of Berkovich, *Spectral theory and analytic geometry over non-Archimedean fields* (1990), Proposition 3.4.7(3)–(4), pp. 66–67. The inverse image on the analytic étale site and the derived functors of compactly supported sections follow Berkovich, *Étale cohomology for non-Archimedean analytic spaces* (1993), §4.1, p. 82, and §5.1, pp. 96–97.
