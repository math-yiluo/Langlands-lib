# Local invariant distributions after split and central integration

`KPTraceEquivariantFamily` describes a complex-linear family of continuous
compactly supported functions on a group $Y$, indexed by Schwartz–Bruhat
functions on a local group $X$. For every conjugation on $X$ there must be
a conjugation on $Y$ inducing the same transformation of the family.

Let $e:Y\simeq P\times M$ be a topological group isomorphism with $P$
commutative. First integrate over $P$ with a fixed Haar measure and the
normalization in `kpTraceNormalizedSplit`. Then apply `kpTraceCutoffAverage`
using the centre of $M$, a continuous character, a cutoff and a measure finite
on compact sets. The lemma `KPTraceEquivariantFamily.splitCut` shows that
the resulting family on $M$ still has the same properties.

`kpTraceSplitDistribution` proves `KPTraceSplitDistributionStatement`.
Assume $M$ is locally compact, second countable and Hausdorff, equipped
with a bi-invariant Haar measure, and $\Gamma$ is a discrete subgroup.
If each averaged test admits an operator trace on $\Gamma\backslash M$,
then these traces are precisely the values of a conjugation-invariant
distribution on $X$.

This is a consequence of `kpTraceOperatorDistribution` for the two
averages used in adelic trace comparison. The proof checks additivity by
bounding the support in the first integral by the projection of the
original compact support and in the second by the cutoff support.
Constant factors pass through both integrals. Continuity and compact
support follow from `kpTraceNormalizedSplit_test` and
`kpTraceCutoffAverage_compact`. Conjugation by $b$ on $Y$ fixes the
$P$ coordinate and conjugates the $M$ coordinate by the second component
of $e(b)$. Since the cutoff integral translates by central elements,
it also intertwines that conjugation. The quotient trace result therefore
applies to the averaged family.
