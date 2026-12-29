# Orders of the induced discriminant on the diagonal curve

For an induced datum $A$ with root index set $I_H$, evaluate the discriminant
from `InducedDiscriminantChart` on the tuple of sections of degree $m$.
On each chart this defines `inducedDiscriminant` in the deck fixed ring.
Indeed, equivariance on the generators identifies deck translation of this
evaluation with evaluation of the translated polynomial, which is invariant.
The induced discriminant divides the ambient discriminant there. Polynomial
divisibility gives a quotient upstairs and, for a nonzero divisor element,
cancellation shows that the quotient is fixed. When the element is zero the
ambient discriminant also vanishes.

Suppose the ambient discriminant on the first chart is nonzero. Write $f_H$
for the induced discriminant there, $o$ for the marked point, $T$ for the
list of other ambient zeroes, and $e$ for the degree of the projection.
`BranchList.inducedTotalOrder` gives

$$
 \operatorname{ord}_o(f_H) + \sum_{v\in T} [k(v):k]\operatorname{ord}_v(f_H)
 = m e |I_H|.
$$

The common chart gives weight $|I_H|$, so the two evaluations glue in
degree $m|I_H|$. Divisibility gives nonvanishing on the opposite fibre
and allows the same list of places as for the ambient system, including
places of induced order zero. The reciprocal chart colength formula and
`PrincipalOrders.colength_eq_sum` now give the identity. The marked point
has residue degree one.

The marked expansion on either chart defines a normalized valuation on the
fixed ring. Integrality gives the lower bound zero, divisibility by the series
parameter gives the lower bound one on the maximal ideal, and the fixed
parameter realizes one. For a represented regular parameter,
`induced_retained_order` identifies the valuation of the root product of a
restricted toral representative with the marked order using `aeval_common`.
On the split auxiliary chart the element lies outside the centre of the
valuation by ambient nonvanishing, giving `induced_split_order` equal to zero.
