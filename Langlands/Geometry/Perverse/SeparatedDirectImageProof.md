# Locality of constructible direct image

`Langlands.Geometry.Perverse.separatedDirectImage` proves
[`SeparatedDirectImageStatement`](SeparatedDirectImage.md). Let $f:Y\to X$
be separated of finite type, with $X$ of finite type over a field $k$ of
characteristic different from $\ell$. The argument allows $X$ to be
nonseparated over $k$.

## Bounded constructibility

When $X$ is separated over $k$, so is $Y$ by composition.
`pushStable_separated_base` then applies the WeilConjectures theorem
`boundedConstructible_rightDerivedLowerStar_obj_of_ringChar_ne` to $f$ as a
morphism over $\operatorname{Spec} k$.

In general $X$ is noetherian. In `pushStable_of_separated` we use compactness
to choose a finite affine open cover of $X$. For each member $j:U\hookrightarrow X$
let $p:Y\times_X U\to U$ and $g:Y\times_X U\to Y$ be the projections. The
morphism $p$ is separated of finite type by base change. The affine scheme $U$
is separated over $k$ and is of finite type since $j$ is quasi-compact.
For $K$ bounded constructible on $Y$, the preceding lemma thus applies to
$g^*K$ and $p$. Both $j$ and $g$ are open immersions, hence weakly étale.
`isIso_baseChangeMap_of_weaklyEtale` gives
$$
 j^* Rf_* K \simeq Rp_* g^* K.
$$
This proves bounded constructibility on each member of the cover, and
`boundedConstructible_of_openCover` gives it on $X$.

## The lower bound and the counit

Given `PushStable ℓ f`, the adjunction $f^*\dashv Rf_*$ restricts to `Db`.
For an immersion $f$, [`le_pull`](ImmersionSupportProof.md) carries every
test object $A$ of upper bound $n-1$ to one of the same upper bound. If $K$
has lower bound $n$, all morphisms $f^*A\to K$ vanish. In `ge_push`, the
adjoints of any $A\to Rf_*K$ and of the zero morphism are therefore equal.
Injectivity of the adjunction bijection gives the lower bound for $Rf_*K$.

`isoCounitRestrict` treats restriction of an adjunction along fully faithful
functors. Applying the inclusion to a component of the restricted counit gives
the ambient counit component composed with comparison isomorphisms. The
inclusion reflects isomorphisms, so invertibility of the ambient counit
suffices. For an open or closed immersion, `isIso_pullPush_counit` obtains
that invertibility from the corresponding WeilConjectures instance for the
derived adjunction.
