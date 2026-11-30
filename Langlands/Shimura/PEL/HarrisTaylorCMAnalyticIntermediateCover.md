# A common analytic Galois cover for a CM level inclusion

## Setting

Fix the normalized Harris CM datum: a central simple unitary datum `D` over the CM extension $F/E$, an imaginary quadratic field $L$ with a homomorphism $L\to F$ and a complex embedding of $L$, and signature charts `C` for the resulting CM section. The analytic declarations of this module take as explicit hypotheses the statements on which the CM moduli problem is built, namely `pullbackTensorComparisonIsIsoStatement`, `PullbackTensorCompositionStatement`, `PullbackTensorUnitCoherenceStatement`, `ExplicitPullbackTensorAssociativityStatement`, `TensorMonoidalLeftUnitorComparisonStatement`, `PullbackTensorSymmetryStatement`, `PicardZeroPullbackStatement`, `MumfordBundlePicardZeroStatement`, `PicardZeroUniversalBaseChangeStatement`, `DualAbelianBaseChangeNaturalityStatement`, `PolarizationBaseChangeStatement`, `RelativeFiniteWeilTransitionStatement`, `Global.RationalProfiniteIntegerAdeleComparison` and `TorsionFiniteEtaleStatement`.

They are conditional in addition on a proof `q` of `CMRepresentabilityStatement`, which says that the moduli functor of every small CM level is representable over $F$; this module does not prove it. Let $K$ be a complete nontrivially normed ultrametric field with an $F$-algebra structure. The analytic tower `cmFieldAnalyticTower` consists of the localized analytifications $X_{U,K}^{\mathrm{an}}$ of the scheme levels chosen by `q` after base change to $K$, with their transporter maps. Fields, schemes and analytic atlas indices lie in universe zero. All covers and étaleness results below concern this tower and no other model of the levels.

## Residual subgroup

For small CM levels $W\subseteq V\subseteq U$ with $W$ normal in both $U$ and $V$, `smallCMResidualSubgroupMap` is the injection $V/W\to U/W$ induced by inclusion. Its range `smallCMResidualSubgroup` is the image of $V$ under $U\to U/W$. The index of that range in $U/W$ equals $[U:V]$. The proof uses quotient induction and the index formula under the surjective quotient homomorphism, whose kernel is contained in $V$. This part is purely group-theoretic and uses neither `q` nor $K$.

## The intermediate cover

In the setting above, `cmFieldAnalyticIntermediateGaloisCover` is an analytic Galois cover structure on the forgetting map $X_{W,K}^{\mathrm{an}}\to X_{V,K}^{\mathrm{an}}$ of the tower, with deck group the subgroup `smallCMResidualSubgroup` of the full deck group $U/W$. It is obtained from the normal cover `cmFieldAnalyticNormalGaloisCover` for $W\subseteq V$ by relabeling its deck group $V/W$ through the isomorphism onto the range of the injection. The relabeling preserves the deck graphs, their coverage and their pairwise disjointness. The normal covers for $W\subseteq V$ and $W\subseteq U$ require geometric coarse rigidity at $V$ and at $U$, which the theorem `cmSmallLevelRigidity` supplies at every small level.

`cmFieldAnalyticIntermediateGaloisCover_deck` states that each deck map of the intermediate cover equals the deck map of the normal cover for $W\subseteq U$ at the same element of $U/W$. Both deck actions use the same inverse-right transporter on a representative from $V$, so the subgroup action is the restriction of the full action. `cmFieldAnalyticIntermediateGaloisCover_comp` states that the forgetting maps $X_{W,K}^{\mathrm{an}}\to X_{V,K}^{\mathrm{an}}\to X_{U,K}^{\mathrm{an}}$ compose to the forgetting map from $W$ to $U$; it is the functorial image of the composition law of the subgroup inclusions.

## Étaleness of transporters

`cmFieldAnalyticTower_map_etale` states that for every morphism $V\to U$ of small CM levels, the corresponding map of the same tower `cmFieldAnalyticTower` over $K$ is étale. The proof applies the represented-scheme transporter theorem `cmSchemeTower_map_etale_of_dominantCriterion` to the scheme levels chosen by `q`, with the theorems `relativeDualSchemeExistence`, `relativeDualSchemeGeometry`, `cmSmallLevelRigidity` and `DominantUnramifiedEtaleProof.dominantUnramifiedEtale`. It then uses the analytic étale level functor `cmFieldAnalyticEtaleLevels` with the affine étaleness comparison `strongEtaleSmallIndexComparison`.

## Sources

The representability of the moduli problem at small level, the level maps and the normal deck covers are those of Harris and Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties* (2001), §III.1, pp. 90–91. There representability is a theorem for the fixed datum; here it is the hypothesis `CMRepresentabilityStatement`. The intermediate construction uses those covers on localized analytifications over $K$, whose étaleness comparison follows Berkovich, *Spectral Theory and Analytic Geometry over Non-Archimedean Fields* (1990), Proposition 3.4.6(3), pp. 65–66.
