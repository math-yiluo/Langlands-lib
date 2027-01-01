# Transporting a partition of a signed Galois set

`Langlands.Endoscopy.Cover.baerNaturality` proves
[`BaerNaturalityStatement`](BaerNaturality.md). The construction combines
Kaletha's tuple presentation (Remark 3.1.3, p. 1238) with Example 5.1.3
and Construction 5.1.5 (p. 1259). It gives a naturality identity for the
quotient of a pair of covers used in Remark 6.4.6, pp. 1284–1285.

## The lift on tuples

Let $f:S\to T$ be the torus morphism and $\pi:R_S\to R_T$ the signed
reduction. The reduction is surjective by definition. Assuming injectivity,
the fibre over $\pi(a)$ is $\{a\}$, so the sum in (5.5.1), p. 1274, reduces
to $f_K^*\bar{\pi(a)}=\bar a$. This proves `IsReduction` equivalent to
`PullsLabels`, even when distinct indices have the same label.

On a full tuple, retain the central sign and use `carry` on the other
components. The resulting map is

$$M(z,t,x)=(z,f(t),y),\qquad y_b=x_{\pi^{-1}(b)}.$$

The inverse occurs because Example 5.1.3 indexes from the target to the
source. Equivariance and injectivity identify the stabilizers of $a$ and
$\pi(a)$ and the sets of automorphisms sending them to their negatives.
In particular, symmetry is preserved in both directions. By
`TransferFactor.pointValues_pointImage`, the value of $\bar{\pi(a)}$ at
$f(t)$ equals the value of $\bar a$ at $t$. Hence the ratio equation at
symmetric indices and the prescribed value at asymmetric indices both
hold for $y$. Galois equivariance follows from that of $x$ and $\pi$.
Each new coordinate is a projection and `continuous_affinePointsTarget`
gives continuity on rational points, so $M$ is a continuous homomorphism.

## Passing to the cover

The stabilizer and negation calculations identify the field units and the
witnesses for `IsNorm` at corresponding indices. Thus `normSign_eq` gives
equal signs there. In `orbit_product`, `Quotient.congr` induces a bijection
$w$ of signed orbits. For each source orbit $O$, the image of its chosen
representative and the chosen representative of $w(O)$ lie in the same
target orbit. By [`baerCoordinates`](BaerCoordinatesProof.md), the norm
factor of the transported tuple is constant on that orbit. Reindexing the
finite product now gives equal norm products, including for the empty set.

Suppose both data satisfy `IsDoubleCover`. A tuple representing the identity
has base point $1$ and the product of its central sign with its norm product
is $1$. Both equations persist under $M$. Thus `descend` can use
`MonoidHom.liftOfSurjective` to obtain $g$ satisfying

$$g\circ D.\mathrm{present}=E.\mathrm{present}\circ M.$$

The presentations are open quotient maps by `baerCoordinates`, so this
identity gives continuity of $g$. The tuples $(z,1,1)$ show that $g$ fixes
signs, and the point coordinate gives the required projection. The tuple
law determines $g$ uniquely because every element has a representative and
$\pi$ is surjective. This uniqueness concerns lifts with the specified tuple
law, in keeping with the ambiguity of lifts in Fact 5.1.2(2), p. 1259.

Applying [`cartesianLift`](CartesianProof.md) to the two exact sequences
identifies the source cover with the pullback by $x\mapsto(g(x),D.\mathrm{projection}(x))$,
as in Definition 5.1.1 and Fact 5.1.2(1), p. 1258. For $f=\mathrm{id}$,
projection to the first coordinate has continuous inverse
$y\mapsto(y,E.\mathrm{projection}(y))$. Composing these multiplicative
homeomorphisms gives the reindexing isomorphism.

## The Baer square

Let $a,b,d$ be the given transports on the two summands and their union,
and $c,c'$ the given comparison homeomorphisms. Represent a class in the
source Baer sum by two tuples $p,q$ over the same point. First join them
using `c.join` and transport by $d$. Alternatively, transport $p,q$ by
$a,b$ and join using `c'.join`. Both tuples have sign $p_1q_1$ and base
point the image of the common point under $f$. Every target index is the
image of a source index, which lies in one of the two summands. The
corresponding compatibility of the partitions and the tuple laws give
identical coordinates there. This step only uses surjectivity of the
index maps.

On the quotient class, `GroupTheory.baerSumMap` reduces by definition to
the class of the mapped pair. Thus the tuple equality proves
$d\circ c=c'\circ m$ for this very map $m$. Continuity follows by writing
$m=(c')^{-1}\circ d\circ c$.

All page references are to T. Kaletha, *On L-embeddings and double covers
of tori over local fields*, Amer. J. Math. 148 (2026), source
`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.
