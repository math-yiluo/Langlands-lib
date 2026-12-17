# Vanishing against the dualizing complex

`Langlands.Geometry.Perverse.dualizingVanishing` proves
`DualizingVanishingStatement`. Let $X$ be separated of finite type over a
perfect field of prime characteristic different from $\ell$, with
$\dim X\le d$. If $B$ has ordinary degrees at most $b$, $A$ satisfies the
middle upper bound `le ℓ X n A`, and $b+n<-d$, then every morphism
$B\otimes A\to\omega_X$ in the bounded constructible category vanishes,
where $\omega_X$ is `dualizingComplex' ℓ X`.

## Local steps

`isLE_pull` shows that derived pullback along any morphism preserves an
ordinary upper bound, since it is computed degreewise on ordinary cohomology
(`pullOrdinaryIso`). The middle bound is preserved under pullback along an
immersion by `le_pull` of `Langlands.Geometry.Perverse.ImmersionSupportProof`.

*Smooth stratum* (`smoothTest`). Let $X$ be irreducible and smooth of
relative dimension $e$, so $\dim X=e$, and let $A$ have locally free
cohomology sheaves. Then `lisseSupportBound` turns `le ℓ X n A` into the
ordinary bound $n-e$, and `DerivedCategory.isLE_tensor` gives $B\otimes A$
ordinary degrees at most $b+n-e$. Smooth purity (`dualizingComplexSmoothIso`)
identifies $\omega_X$ with the Tate twist $\overline{\mathbf Q}_\ell(e)$
shifted by $2e$, which lies in degrees at least $-2e$. Since
$b+n-e<-2e$ when $b+n<-e$, the orthogonality of the ordinary t-structure
kills every map $B\otimes A\to\omega_X$.

*Extension by zero* (`shriekTest`). For a morphism $j\colon Y\to X$ over the
field, the adjunction $Rj_!\dashv j^!$, the monoidal structure of $j^*$ and
$j^!\omega_X\simeq\omega_Y$ (`dualizingComplexComp`) give a bijection
between maps $Rj_!j^*(B\otimes A)\to\omega_X$ and maps
$j^*B\otimes j^*A\to\omega_Y$. So vanishing of all maps of the second kind
gives vanishing of all maps of the first kind.

*Closed immersion* (`closedTest`). For a closed immersion $i$, the comparison
$Ri_!\simeq Ri_*$ and the two pullback bounds reduce vanishing of all maps
$Ri_*i^*(B\otimes A)\to\omega_X$ to `DualizingBound` on the source of $i$.

*Reduction* (`fromReduction`). For the closed immersion $r$ of the reduced
subscheme, the unit $B\otimes A\to Rr_*r^*(B\otimes A)$ is an isomorphism
(topological invariance), so `DualizingBound` passes from the reduction to
$X$ by the closed immersion step.

*Open–closed step* (`fromOpen`). Let $j$ be a quasi-compact open immersion
from an irreducible scheme smooth of relative dimension $e$ with
$b+n<-e$, on which $A$ restricts to a complex with locally free cohomology,
and let $i$ be the closed complement. By the first two steps, a map
$f\colon B\otimes A\to\omega_X$ vanishes on $Rj_!j^*(B\otimes A)$. Exactness
of Hom on the open–closed triangle
(`exists_distTriang_openClosed_boundedConstructible`,
`Triangle.yoneda_exact₂`) factors $f$ through
$Ri_*i^*(B\otimes A)$, and the closed immersion step shows that the factor
vanishes when `DualizingBound` holds on the complement.

## Noetherian induction

`inductionTest` proves, by well-founded induction on closed subsets $C$ of
$X$, that `DualizingBound ℓ Z b n` holds for every closed subscheme $Z$ with
image in $C$. This follows the pattern of
`triangEnvelope_lisseGenerator_lowerStar` in
`WeilConjectures.TraceFormula.ConstructibleGeneration`. By the reduction step
one may assume $Z$ reduced. If $Z$ is empty, $B\otimes A$ is zero. Otherwise
`genericLissity` (which needs the perfect base field) gives a nonempty
irreducible affine open $U\subseteq Z$, smooth of some relative dimension
$e$, on which $A$ has locally free cohomology. As $U$ embeds in $X$,
$e=\dim U\le\dim X\le d$, so $b+n<-e$. The image of the closed complement
of $U$ is a closed subset strictly smaller than $C$, because it misses the
image of a point of $U$. The induction hypothesis gives `DualizingBound` on
the complement and the open–closed step concludes. `dualizingVanishing` is
the case $C=X$ and $Z=X$ with the identity.
