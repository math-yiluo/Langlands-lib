# Opposite quotient measures for the two Weyl integrals

`ReflectionAdjoint.ArthurRadicalStatement` separates two questions about the
measure in Arthur, *The Endoscopic Classification of Representations* (2013),
p. 82, (2.3.7). The first is whether the measures for a lift and its inverse
have the same normalization. The second is how that normalization compares
with the product in `MainDiagram.RadicalMeasureStatement`.

Let $N$ be the maximal unipotent radical of a `MainDiagram.Reflection` and
let $U$ be a subgroup disjoint from $N$, intended to be the opposite radical.
Write $q:N\to(U\cap N)\backslash N$ for the projection. Give this quotient
a nonzero measure $\xi$ finite on compact sets and invariant under right
translation by $N$. Assume that maps $i,j$ from this quotient to the two
Weyl quotients for $w$ and $w^{-1}$ send each representative $n$ to its
class and carry $\xi$ to $\mu,\mu'$ respectively. In the maximal reflection
case, the images of $N$ under conjugation by both representatives are the
opposite radical. The two Weyl quotients then have precisely the same
representatives as the quotient above. The transport in this description
is by the identity on $N$.

There exists a two-sided Haar measure $dn$ on $N$ that gives both
`Geometry.forward` and `Geometry.reverse` of `WeylAdjoint` by projection.
This works for any scale of $\xi$ and requires no choice of the Haar measure
on the ambient group used in the compact pairing.

## Exact comparison with the additive chart

Fix a self-dual additive Haar measure $dx$ for $\psi$ on the base field $F$
using `HarmonicAnalysis.IsSelfDual`. Let $C:F^d\times F^e\to N$ be a
`RadicalChart`. For any $S\subseteq F$ of positive finite measure,
$dn=C.\mathrm{volume}(dx)$ if and only if `ArthurBox` holds, namely
$$
  \xi\bigl(q(C(S^d\times S^e))\bigr)=dx(S)^{d+e}.
$$
In particular the forward measure is then `Reflection.maximalMeasure` of
the same `volume` that enters the comparison with the refined parabolic.

For Arthur's convention, $\xi$ is the absolute value of the invariant top
form from the Chevalley basis, with the self-dual field measure. The exact
remaining identification in a given chart is `ArthurBox` for that measure
and one such $S$, for example the ring of integers. This condition records
the scale of the chosen rational basis even for a nonsplit group. The
statement assumes right invariance and the two transports. It does not
construct the pinned form on a matrix model or infer its scale from the
block multiplication law. The role of this scale for the Weyl integral is
as in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3,
§1.7 and Theorem 6.5.1, Step 3.
