# Connected-test comparisons over a coproduct of covering schemes

A morphism from a connected scheme to a scheme coproduct factors through one
summand by the clopen decomposition of its underlying space. The source is
nonempty, so evaluating at a point fixes the summand. The summand inclusion is
monic, which fixes the factor map. Precomposition preserves this factorization.

For a family of maps \(g_i \colon X_i \to B\) with group schemes \(H_i\) over
\(X_i\), `ConnectedChartIsos` compares the actual pullbacks of \(H_i\) and
\(H_j\) along maps \(a \colon T \to X_i\) and \(b \colon T \to X_j\) from a
connected locally Noetherian scheme \(T\) satisfying \(g_i \circ a = g_j \circ b\).
It includes restriction along morphisms between such tests and composition on
triples of maps with a common composite to \(B\).

Suppose a group scheme \(G\) over the coproduct has a specified isomorphism
from its restriction to each summand \(X_i\) to \(H_i\). For a pair of maps
from a connected locally Noetherian test to the coproduct with equal
composites to \(B\), `isoOnFactors` conjugates the chosen chart comparison by
the pullbacks of these specified isomorphisms. Coherence of iterated pullbacks
proves the restriction law, and cancellation of the middle chart comparison
proves the composition law. This gives `toConnectedTestIsos` on the coproduct.
For the same tests and equal composites to \(B\), `toConnectedTestIsos_iso`
computes the comparison using any specified pair of chart lifts.
