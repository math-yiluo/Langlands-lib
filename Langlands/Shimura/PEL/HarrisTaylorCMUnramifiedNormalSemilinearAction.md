# Joint residual level and unramified Galois actions on the CM tower

## Setting

Fix the normalized Harris CM datum: a central simple unitary datum `D` over the CM extension $F/E$, an imaginary quadratic field $L$ with a homomorphism $L\to F$ and a complex embedding of $L$, and signature charts `C` for the resulting CM section. The declarations of this module take as explicit hypotheses the statements on which the CM moduli problem is built, namely `pullbackTensorComparisonIsIsoStatement`, `PullbackTensorCompositionStatement`, `PullbackTensorUnitCoherenceStatement`, `ExplicitPullbackTensorAssociativityStatement`, `TensorMonoidalLeftUnitorComparisonStatement`, `PullbackTensorSymmetryStatement`, `PicardZeroPullbackStatement`, `MumfordBundlePicardZeroStatement`, `PicardZeroUniversalBaseChangeStatement`, `DualAbelianBaseChangeNaturalityStatement`, `PolarizationBaseChangeStatement`, `RelativeFiniteWeilTransitionStatement`, `Global.RationalProfiniteIntegerAdeleComparison` and `TorsionFiniteEtaleStatement`. They are conditional in addition on a proof `q` of `CMRepresentabilityStatement`, which says that the moduli functor of every small CM level is representable over $F$; this module does not prove it. All levels are the analytifications of the scheme levels chosen by `q`.

Let $v$ be a finite place of $F$, and give the completion $F_v$ (`Global.FiniteCompletion F v`) the norm chosen for its isometric embedding into the completed maximal unramified extension, as in `cmUnramifiedSemilinearAnalyticTower`. Let $V\subseteq U$ be small CM levels with $V$ normal in $U$. Fields and atlas indices lie in universe zero.

## The joint action

Apply equivariant analytic scalar extension to the action of $U/V$ on the fine level over $F_v$. The resulting residual deck arrows are morphisms of unramified Galois actions, so the two actions commute. `cmUnramifiedNormalSemilinearAction` combines them as an action of $(U/V)\times\operatorname{Gal}(F_v^{\mathrm{nr}}/F_v)$ in the varying-field analytic category. On a residual representative the action is the actual inverse-right transporter, and on the Galois factor it is the action of the semilinear tower.

## Forgetting map, continuity and étale site

`cmUnramifiedNormalSemilinearProjection` is the original forgetting arrow after scalar extension. It is equivariant for the joint action with trivial residual action at the coarse level. The continuous maps of deck transformations assemble to a jointly continuous point action since the residual quotient has its discrete topology. Composition with the jointly continuous Galois point action proves continuity of the product action on the underlying analytic points.

`cmUnramifiedNormalSemilinearEtaleTopology` equips the twisted varying-field étale site at the fine level with coverings. The twists use the underlying discrete group. An arrow has a product group label and satisfies the corresponding commuting square over the base. The topology uses jointly surjective families of ordinary varying-field étale test maps. The construction uses the two automorphism actions and their equivariance on analytic arrows.

## Sources

Harris and Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties* (2001), §III.1, p. 91, give the finite quotients for normal level covers. Harris, *Galois properties of cohomological automorphic forms on GL(n)* (1999), §4, (4.3), p. 309, uses the unramified field on the Shimura side. Berkovich, *Étale equivariant sheaves on p-adic analytic spaces* (1996), §§1.1–1.2, pp. 1–3, gives the semilinear action and equivariant étale tests, and §1.4, p. 7, describes the discrete group action on those tests. The ordinary point-surjective coverings are from Berkovich, *Étale cohomology for non-Archimedean analytic spaces* (1993), §4.1, p. 82.
