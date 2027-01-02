# Proof of finiteness and local constancy of the pinned normalizer action

`Langlands.Endoscopy.MW.matrixOuter` proves
[`MatrixOuterStatement`](MatrixOuter.md).
Write $B=R(G(\mathbb C))$ and let $N$ be the normalizer of $B$ in the
complex general linear group.

First use `exists_lift_conj` to lift each conjugation to an algebraic
automorphism and `exists_normalizerAction` to obtain a homomorphism
$\pi$ trivial on $B$. A pinned lift of $\pi(x)$ is implemented by a
matrix in $Bx$. If two pinned lifts are implemented in this coset,
then their implementing matrices differ on the left by $R(k)$ for a
point $k$ of $G$. Consequently the lifts differ by conjugation by $k$,
using `implements_unique`. The projection of `pinnedAutomorphismGroup`
kills this inner automorphism and is a left inverse to the pinned lift.
This proves the characterization in both directions.

For finiteness take the composite of the pinned torus inclusion with
$R$. For any value $a$ of $\pi$, its pinned lift acts by conjugation by
some matrix. The identity on points gives an equality of morphisms by
`hom_ext_rationalPoints`, using smoothness of $G$. The pinning square
now gives an element of the normalizer of the composite torus whose
action on characters is the weight map of $a$. This embeds the image of
$\pi$ into the finite Weyl image of the composite by
`splitTorusWeylImageFinite` and `equiv_ext_of_weightMap`.

Finally $B$ is closed because $R$ induces a closed embedding on points.
The two inclusions for conjugation by $x$ and $x^{-1}$ show that $N$ is
closed. The embedding $x\mapsto (x,x^{-1})$ realizes the general
linear group as a closed subspace of a product of matrix spaces. Thus
both it and $N$ are locally compact and $\sigma$-compact.

For a fixed $a$, the set of pairs $(x,b)$ with $x\in N$, $b\in B$
and $bx$ implementing the pinned lift of $a$ is closed in
$N\times\mathrm{GL}_n(\mathbb C)$, since it is defined by continuous
equalities for every point of $G$. As a closed subset of a $\sigma$-compact space,
this set is a countable union of compact sets. Projecting them gives a
countable compact cover of the fiber of $a$. The fibers form a finite cover of
$N$, which is locally compact Hausdorff. By the Baire category theorem
one compact piece has nonempty interior. Translating this piece by the
inverse of an interior point shows that the kernel contains a
neighborhood of the identity, hence is open.
