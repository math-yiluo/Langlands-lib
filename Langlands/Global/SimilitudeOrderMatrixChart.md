# Matrix charts of completed orders

Let \(\Lambda\) be an additively finitely generated order spanning a rational
algebra. The lemma `eventually_mem_localCompletedOrder_iff_basis` describes
its completion by integral coordinates in any rational basis at almost every
finite place. The proof starts with a basis of the order and uses integrality
of the entries of the two change of basis matrices outside a finite set.

Suppose the rational algebra is central simple of dimension \(n^2\) over
a number field \(E\). For charts at the places of \(E\) above a rational
place \(v\), `completedMatrixOrder` pulls the product of their integral matrix
rings back to the completed algebra. The theorem
`eventually_completedMatrixOrder_eq` chooses charts for which this pullback
equals the completion of \(\Lambda\) at almost every \(v\). It uses
`KottwitzIntegralSplit` for the integral split charts over \(E\) and
`KottwitzCompletedLattices` to compare their integral coordinates with those
of the rational tower basis.
