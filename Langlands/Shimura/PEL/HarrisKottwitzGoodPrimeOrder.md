# Unramified matrix algebras and maximal completed orders

The local data in §5 of Kottwitz's *On the λ-adic representations associated to
some simple Shimura varieties* (Invent. Math. 108, 1992, pp. 653–665) include
the unramified matrix factors and the maximality of the completed order.
The following results verify these properties for a matrix chart.

`isUnramifiedMatrixProductAt_of_chart` uses `padicMatrixChart` to exhibit
the factors. In each completion, the base uniformizer generates the upper
maximal ideal because the ramification index is one. The residue field
extension is separable over a finite field, so the extension of completed
integer rings is formally unramified. The valuation criterion identifies the
upper completed integer ring with the integral closure of the \(p\)-adic
integers.

`integralMatrixOrder_maximal` proves that any finite algebra over the \(p\)-adic
integers containing the product matrix order is contained in it. For each
entry of a matrix in the larger algebra, multiplication by matrix units
isolates the entry in a diagonal corner. Integrality passes to the factor
and then to the entry through the diagonal algebra. The valuation criterion
puts the entry in the completed integer ring.
