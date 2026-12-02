# Derived compact trace for normal forgetting in the CM tower

## Setting

Fix the normalized Harris CM datum: a central simple unitary datum `D` over the CM extension $F/E$, an imaginary quadratic field $L$ with a homomorphism $L\to F$ and a complex embedding of $L$, and signature charts `C` for the resulting CM section. Every declaration of this module takes as explicit hypotheses the statements on which the CM moduli problem is built, namely `pullbackTensorComparisonIsIsoStatement`, `PullbackTensorCompositionStatement`, `PullbackTensorUnitCoherenceStatement`, `ExplicitPullbackTensorAssociativityStatement`, `TensorMonoidalLeftUnitorComparisonStatement`, `PullbackTensorSymmetryStatement`, `PicardZeroPullbackStatement`, `MumfordBundlePicardZeroStatement`, `PicardZeroUniversalBaseChangeStatement`, `DualAbelianBaseChangeNaturalityStatement`, `PolarizationBaseChangeStatement`, `RelativeFiniteWeilTransitionStatement`, `Global.RationalProfiniteIntegerAdeleComparison` and `TorsionFiniteEtaleStatement`.

They are conditional in addition on a proof `q` of `CMRepresentabilityStatement`, which says that at every small CM level the CM moduli presheaf is represented by a smooth $F$-scheme with a closed immersion into projective space (`IsHProjective`); this module does not prove it. The scheme tower `cmSchemeTower` consists of the schemes $S_U$ chosen by `q` with their transporter maps. Let $k$ be a complete nontrivially normed ultrametric field with an $F$-algebra structure; the analytic level $X_{U,k}^{\mathrm{an}}$ is the object at $U$ of `cmFieldAnalyticTower`, the localized analytification of the base change $S_{U,k}$. The input fields, the scheme data and the analytic atlas indices lie in universe zero; the geometric point fields chosen by `chooseCommonPointField` have their carriers in universe one.

The declarations take moreover:

- small CM levels $V\le U$ (`hVU`) with $V$ normal in $U$; the residual group $\Gamma=U/V$ (`SmallCMResidualGroup D U V`) is finite (`smallCMResidualGroup_finite`);
- the geometric coarse rigidity `CMGeometricCoarseRigidity` at $U$ (`hRigid`), which the Library theorem `cmSmallLevelRigidity` supplies;
- a proof `hSmall` of `StrongEtaleSmallIndexComparisonStatement`, which the Library theorem `SaturatedAtlasPresentation.strongEtaleSmallIndexComparison` supplies;
- a commutative ring $R$ in universe zero such that `ModuleCat.{1} (ULift R)` has a derived category in some universe $w$ (an instance argument `HasDerivedCategory`).

The forgetting map $S_V\to S_U$ is étale by the Library theorem `cmNormalProjection_etale_of_dominantCriterion`, applied with `relativeDualSchemeExistence`, `relativeDualSchemeGeometry`, `hRigid` and `DominantUnramifiedEtaleProof.dominantUnramifiedEtale`, and finite by `cmNormalProjection_isFinite_of_dualGeometry`, applied with the first two of these. `cmFieldAnalyticNormalGaloisCover` makes $X_{V,k}^{\mathrm{an}}\to X_{U,k}^{\mathrm{an}}$ an analytic étale Galois cover with deck group $\Gamma$ acting by the inverse right transporters. Both analytic levels are Hausdorff (`cmFieldAnalyticLevel_t2Space`). The compactly supported complexes `cmFieldAnalyticCompactComplexOf` at $V$ and $U$ take supports in the points with values in the fields chosen by `chooseCommonPointField`, with the geometric point axioms `EtaleSite.geometricPointStatement`; the projections from these points are surjective (`cmChosenPointProjection_surjective`).

## The trace for identified coefficients

Let $M$ and $N$ be inverse diagrams, indexed by $\mathbb N^{\mathrm{op}}$, of étale sheaves of $R$-modules on $S_U$ and $S_V$, and let $e$ be an isomorphism from the restriction of $M$ along $S_V\to S_U$ to $N$.

- `cmFieldAnalyticNormalCompactComplexTrace` is a natural transformation from the inverse diagram of compactly supported complexes of $N$ at $V$ to that of $M$ at $U$. At each index it first applies the compactly supported complex at $V$ to the inverse of the isomorphism between the analytic restriction of the lifted analytic pullback of $M$ and the lifted analytic pullback of $N$; this isomorphism is `cmFieldAnalyticLiftedCoefficientRestrictionIso` followed by the image of $e$. It then applies the derived Galois trace `etaleGaloisCompactComplexTrace` of the cover to the lifted analytic pullback of $M$.
- `cmFieldAnalyticNormalCompactComplexRestriction_trace`: the proper restriction `cmFieldAnalyticCompactComplexRestriction` with coefficient map $e$, followed by this trace, equals $|\Gamma|$ times the identity of the inverse diagram of complexes of $M$. At each index the two coefficient identifications cancel, and `etaleGaloisCompactComplexRestriction_trace` gives the degree law for the analytic cover.

## The Harris coefficient system

Assume moreover that $A$ is finite-dimensional over $\mathbb Q$. Let $K$ be a number field, $W$ a finite-dimensional $K$-vector space with an algebraic representation $\rho$ of `D.rationalInvolution.baseChange K`, $p$ a finite place of $\mathbb Q$, $m\neq 0$ a natural number, and take proofs of `RelativeDualSchemeExistenceStatement` and `RelativeDualSchemeGeometryStatement`. Let $M$ be the Harris coefficient system `cmHarrisCoefficientSystem` at $U$, over $R$ = `HarrisCoefficientIntegers K p`, and $N$ its algebraic restriction along $S_V\to S_U$.

- `cmFieldHarrisAnalyticNormalCompactComplexTrace` is the trace above for this pair with $e$ the identity. Its target is `cmFieldHarrisAnalyticCompactComplex`, the inverse diagram of compactly supported complexes of the Harris system at $U$, with all its coefficient reduction maps.
- `cmFieldHarrisAnalyticNormalCompactComplexRestriction_trace`: proper restriction with the identity coefficient map, followed by this trace, is $|\Gamma|$ times the identity.

The fine system here is the restriction of the coarse Harris system. For a fine system built from an independently chosen lattice at $V$, the general trace applies once an isomorphism of algebraic coefficient diagrams is given; this module constructs no such isomorphism.

## Sources

The normal levels, the forgetting map and the residual quotient are those of Harris and Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties* (2001), §III.1, p. 91, where representability is a theorem for the fixed datum and here is the hypothesis `CMRepresentabilityStatement`. The degree law for finite étale maps of constant rank and the trace on compactly supported cohomology are those of Berkovich, *Étale cohomology for non-Archimedean analytic spaces* (1993), Theorem 5.4.1(d), p. 107, and the paragraph preceding Remark 5.4.2, p. 109. The algebraic representation and the reductions of its stable lattice are those of Harris, *Galois properties of cohomological automorphic forms on GL(n)* (1999), §3, pp. 306–308, and the inverse system of descended sheaves after (4.8), p. 311.
