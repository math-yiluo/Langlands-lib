# Jordan factors of a compact endoscopic coordinate

`Langlands.Endoscopy.Weighted.Unramified.diagramJordan` proves
[`DiagramJordanStatement`](DiagramJordan.md): over a characteristic-zero
nonarchimedean local field $F$ with residue characteristic $p$, a compact
point $\gamma$ of the endoscopic group $H$ over the separable closure that
satisfies the central twisting equation `Z.RationalH` and has commutative
centralizer has a commuting
factorization $\gamma=u\epsilon=\epsilon u$ with $u$ topologically
unipotent and fixed by every Galois automorphism and $\epsilon$ of finite
order prime to $p$, and these two factors are unique. This is the compact
factorization used in the descent of Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §§1.4, 4.2 and 5.1.

The proof applies [`twistedJordan`](TwistedJordanProof.md), the proof of
[`TwistedJordanStatement`](TwistedJordan.md), to ordinary groups: the
twisted space `TwistedSpace.ofAut (MulEquiv.refl G)` of a topological group
$G$ realized in $G$ itself by the identity (`ordinary`). The topology on
the separable closure comes from the spectral norm of the local field,
which makes it a normed $F$-algebra.

## A unipotent open subgroup of the cyclic closure

Let $A$ be a normed ring with $\|p\|_A<1$. The private lemma
`ToralDensity.eventual_pow` shows that every $x$ near one satisfies
$x^{p^n}\to1$. Choose $q$ strictly between $\|p\|_A$ and $1$. The
geometric sum $f(x)=\sum_{i<p}x^i$ is continuous and equals $p$ at one, so
$\|f(x)\|<q$ on some ball about one. Since $x^p-1=f(x)(x-1)$, induction
gives $d(x^{p^n},1)\le q^n\,d(x,1)$ on that ball. This is the contraction
argument also used in the module `Exponential.UnipotentOpen`, written here
for an arbitrary normed ring and without completeness.

Let $K$ be a compact commutative Hausdorff topological group with a
continuous injective homomorphism $\rho$ into such a ring
(`openSubgroup`). Compactness and separation make $\rho$ a closed
embedding, so it reflects the limit $x^{p^n}\to1$. In the commutative group
$K$ the topologically unipotent elements form a subgroup, and by
`ToralDensity.eventual_pow` this subgroup is a neighbourhood of one, hence open.

## Existence of the factors

Let $G$ be a Hausdorff topological group with a continuous injective
homomorphism $\rho$ into a normed ring $A$ with $\|p\|_A<1$, and let
$x\in G$ be compact (`existsJordan`). Its cyclic closure $K$ is compact and
commutative, so the previous paragraph gives an open subgroup of
topologically unipotent elements of $K$. The existence clause of
`twistedJordan` for $K$, applied to $x$ with the exponent $m=1$, gives the
factors in $K$. Their images in $G$ form the decomposition of $x$: the
factorization, commutation and finite prime-to-$p$ order are preserved by
the inclusion, and topological unipotence by its continuity.

For the group $H$ over the separable closure (`existsAffine`),
`affineLinearEmbeddingStatement` gives a closed immersion of $H$ into a
general linear group. By `isEmbedding_affinePointsTarget` it induces a
topological embedding on points, and
`GeneralLinear.affinePointsHomeomorph` with the inclusion of units gives a
continuous injective homomorphism into $n\times n$ matrices. In the
operator norm the scalar $p$ has norm $\|p\|<1$: for $n>0$ the algebra map
is isometric, and for $n=0$ the matrix ring is zero. Finally
$\|p\|<1$ in the separable closure because $p^k\to0$ in $F$, by
`valuation_residueChar_lt_one` and
`LocalField.valuation_lt_one_iff_tendsto_pow`, and the algebra map is
continuous.

## Galois fixity of the unipotent factor

Let $f$ be a continuous endomorphism of $G$, let $z$ be central of finite
order prime to $p$, and suppose $f(x)=zx$ (`fixed`). The fixed subgroup
$J=\{g: f(g)=g\}$ is closed. If $z^n=1$ with $n>0$ prime to $p$, then
$f(x^n)=z^nx^n=x^n$, so $x^n\in J$. The closed subgroup criterion of
`twistedJordan` then gives $u\in J$.

For a Galois automorphism $\sigma$ the spectral norm is invariant under
$\sigma$ (`spectralNorm_eq_of_equiv`), so $\sigma$ is an isometry. By
`continuous_affinePointMap` the induced map on $H$ is continuous. The
equation `Z.RationalH` has this form with $z$ the image of the cocycle
value, which is central by `Z.centerH`. Its order is prime to $p$ because
the cocycle value has this property by `Z.tame` and homomorphisms preserve
it. Hence $\sigma\cdot u=u$.

## Uniqueness

Any two decompositions in `DiagramJordan` are Jordan factorizations of
$\gamma$ in the sense of `IsTwistedJordan` for the ordinary realization of
$H$. The uniqueness clause of `twistedJordan` identifies both factors.
The hypothesis that the centralizer of $\gamma$ is commutative is only
carried into the structure `DiagramJordan`; it is not used to prove
existence or uniqueness.
