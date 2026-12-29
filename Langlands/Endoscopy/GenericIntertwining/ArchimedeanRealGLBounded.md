# Bounded Langlands parameters of tempered real GL blocks

`isBoundedReal_of_tempered` proves that every block in a
[real Hilbert parameter](ArchimedeanGLFactorParameters.md) of an
irreducible unitary tempered representation of $\mathrm{GL}_n(\mathbb R)$
has real exponent zero. Together with
[parameter existence](ArchimedeanGLHarishChandra.md), this gives
`exists_bounded_realHilbertParameter`, the real part of the tempered GL
parameter assertion. This is the boundedness needed for the real GL
factors of the Levi data of Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, [§§1.7 and 2.5](https://arxiv.org/abs/2410.13504).

The proof combines two constraints on the list of real block exponents
$t_i$, with each exponent repeated according to its block rank.

1. Given a [block embedding](ArchimedeanGLPairing.md), `BlockEmbedding.form`
   pulls back the Hilbert inner product. Compact invariance follows by
   equivariance, and [differentiating unitarity](../../Representation/Archimedean/SmoothFunctionalOrbit.md)
   gives skew symmetry for each real Lie algebra element. Evaluating on
   a nonzero eigenvector shows that the corresponding eigenvalue has
   zero real part. On a nonzero image of the real standard intertwiner,
   the identity matrix has eigenvalue
   [`realStandardCentralExponent`](../../Representation/Archimedean/RealStandardCentralExponent.md).
   The two opposite shifts in the exponents of each rank-two block cancel
   by `sum_expDev_eq_zero`. Thus $\sum_i t_i=0$.
2. Partition the ordered list into successive classes of equal exponent,
   and let $d_i$ be the class index at position $i$. The
   [coefficient estimate](ArchimedeanRealStandardRate.md) gives
   $\sum_i d_i t_i\ge 0$.

Every term $(d_i-d_j)(t_i-t_j)$ is nonpositive since the exponents
strictly decrease across distinct classes. Summing over all pairs and
using the first constraint gives $2n\sum_i d_i t_i$, which is
nonnegative by the second constraint. Thus every term vanishes,
so all position exponents agree and the zero sum forces each to vanish.
Each inducing block occupies at least one position. The argument also
covers the empty list.
