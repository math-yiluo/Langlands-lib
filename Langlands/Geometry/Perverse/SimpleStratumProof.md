# From a simple object to its dense smooth stratum

`simpleStratum` proves the presentation in
[`SimpleStratumStatement`](SimpleStratum.md). Let $K$ be simple in the
middle perverse heart on $X$ of finite type over a finite field or its
algebraic closure, with $\ell$ invertible.

## The reduced support

Form the reduced closed subscheme $i:Z\hookrightarrow X$ using the
vanishing ideal of the closed support of $K$. The homeomorphism of $Z$ with
its image and [`simpleSupport`](SimpleSupportProof.md) give irreducibility.
By [`closedHeart`](ClosedHeartProof.md) write
$K\simeq i_* L$ with $L$ simple. The counit for the closed immersion
identifies $i^*K$ with $L$.

`dense_nonzeroLocus_pull` uses the geometric stalk formula for immersions.
For $S$ the nonzero locus of $K$, the nonzero locus of $i^*K$ is $i^{-1} S$.
Since $S$ lies in the image of $i$, the subspace closure formula gives
$\overline{i^{-1}S}=i^{-1}\overline S=Z$. Thus every nonempty open of $Z$
meets the nonzero locus, and restriction of $L$ to that open is nonzero.

## The open and its intermediate extension

The ground field is perfect in both cases. Apply
[`genericLissity`](GenericLissityProof.md) to $L$ to obtain a
smooth irreducible affine open $j:U\hookrightarrow Z$ on which its ordinary
cohomology is lisse. This open is dense by irreducibility of $Z$. Since
$j^*L$ is nonzero, [`openIntermediate`](OpenIntermediateProof.md) gives
simplicity of $A=j^*L$ and boundary vanishing for $L$. The latter gives
$L\simeq j_{!*}A$, where the extension functor carries the normalized
image factorization in `IsOpenIntermediate`.

Let $d$ be the relative dimension of $U$ over the field. Applying
[`lisseHeart`](LisseHeartProof.md) to $A$ gives an irreducible lisse
sheaf $M$ and an isomorphism $A\simeq M[d]$ in the bounded constructible
category. Applying `pushHeart` to the intermediate extension isomorphism
and composing in the heart on $X$ gives
$$
K\simeq i_*L\simeq i_*j_{!*}A.
$$
This construction starts from simplicity of $K$ and makes no converse
claim for arbitrary irreducible lisse sheaves.
