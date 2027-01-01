# The two weight estimates for intermediate extension

Let $j:U\hookrightarrow X$ be an affine open immersion between separated
schemes of finite type over a finite field of characteristic different
from $\ell$. The theorem `affineIntermediateWeights` proves that
[intermediate extension preserves both weight bounds and purity](AffineIntermediateWeights.md).
It applies `affineIntermediateWeights_of_heart_subquotients` to
[affineOpenHeart](AffineOpenHeartProof.md) and
[weightSubquotients](WeightSubquotientsProof.md). The argument follows
the first proof of Beilinson, Bernstein and Deligne, *Faisceaux pervers*,
Astérisque 100 (1982), Corollaire 5.3.2, p. 135.

## Identifying the adjoints

Let $J$ be restriction on the middle hearts, and let $I$ be any functor
with [IsOpenIntermediate](OpenIntermediate.md). Its presentation supplies
adjoints $L\dashv J\dashv R$ and arrows in the heart
$$
 L K \xrightarrow{\pi_K} I K \xrightarrow{m_K} R K
$$
with $\pi_K$ epic and $m_K$ monic. The normalization says that the
composite corresponds to $1_K$ under the two adjunctions. The weight
argument only needs the adjunctions and the two arrow properties.

Use `boundedConstructible_rightDerivedLowerStar_obj` and
[openExtensionStable](OpenRestrictionProof.md) for bounded constructibility
of $Rj_*$ and extension by zero. Since both take heart objects into the
heart, `adjointComparisons` lifts them to functors between hearts. It
restricts `extendPull` and `pullPush` along the fully faithful inclusions
to obtain adjunctions with the given $J$. Uniqueness of adjoints then
gives isomorphisms of underlying complexes
$$
 j_! K \simeq L K, \qquad Rj_* K \simeq R K.
$$

## Passing the bounds to the image

Fix a complex embedding of the coefficient field and $w\in\mathbf R$.
The [arithmetic direct image bounds](ArithmeticDirectBoundsProof.md)
apply to the underlying complex of $K$. If its weights are at most $w$,
then so are those of $Rj_!K$. Compare this direct image to extension by
zero and then to $L K$. Invariance under isomorphism from
[arithmeticExtensions](ArithmeticExtensionsProof.md) gives the bound on
$L K$, so the quotient clause applied to $\pi_K$ gives it on $I K$.

If the weights of $K$ are at least $w$, apply the ordinary direct image
bound to $Rj_*K$. Transport across the second adjoint comparison and use
the subobject clause for $m_K$ to get the lower bound on $I K$. Purity
at $w$ is the conjunction of the two bounds at that same threshold.
