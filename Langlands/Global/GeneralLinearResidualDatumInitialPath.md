# Initial Gram pairing on a path of singleton moves

`HeightIntervalChart.IsSingletonPath X A η` specifies a sequence of bases
$X_t$. Each is admissible with prefix length $t$, gap bound $A$ and cluster
bound $\eta$, and separated modulo half-integers. When interval $j$ is a
singleton and there is another interval, a singleton segment goes from
$X_j$ to $X_{j+1}$. The definition packages the conclusions of
`exists_singletonSegments` and is monotone under decreasing $A$.

For the singleton chart of a datum with $b>0$ blocks,
`DatumGramContour.exists_regularPath` constructs such a sequence for any
$\eta>0$, with the Gram parameter as regular as prescribed whenever
$b\le t+1$. Indeed, if at most one block is in the tail, the left index
of every strictly ordered pair is in the prefix. Increasing the gap bound
before constructing the sequence therefore gives regularity by
`exists_gap_regularAt`.

Assume compactness of the adelic quotient, a cuspidal datum section with
trivial split central characters, a coroot chart and one `HasBlockContinuation`
per Weyl summand. `exists_initialPath` takes the larger of the thresholds
from `exists_integrableInitialKernel` and `exists_blockSum_initial`.
For each such $t$ the Gram contour is regular and its initial kernel is
integrable for every smooth compactly supported test function. Its averaged
pairing is the grouped entry of the continued block sum multiplied by the
positive Haar factor from `exists_initialPlane_scale`. The same sequence
and factor work for all these functions and levels.

`HasHigherDatumContourExpansion.of_initialPath` reduces the higher-rank
expansion to finding continuations and bounds for which each such path
has a grouped entry in the required interval Gram span at some level with
$b\le t+1$. The level $b-1$ is allowed because the last singleton has no
later join target. The lemma uses closure of the span under scalar
multiplication. It assumes the indicated membership.
