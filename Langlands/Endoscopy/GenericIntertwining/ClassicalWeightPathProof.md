# Constructing the classical weight path

The lattice calculation in `classicalWeightPath_of_invariance` uses the
signed coroot action and the invariant-subset criterion in `ClassicalTits`.

The level of a standard Levi $L$ lies in its split central lattice, since
it is fixed by the diagram action and pairs to zero with every Levi
coroot. Thus a positive coroot has zero restriction exactly when it is a
Levi coroot (`restrict_zero_iff`). Every positive nonzero restriction
evaluates strictly positively on this level by dominance, proving sign
separation. Based transport sends the zero-restriction positive coroots
to positive coroots.

For a relative element $a$, `center_iff` uses injectivity and Galois
equivariance to transport the fixed-point condition. Orthogonality and
transport of the positive Levi systems take care of the remaining
equations of the split centre. Precomposition with the inverse action
on the lattice defines transport of test functions. Orthogonality gives
the intertwining of restriction on the split centre, and both sides
vanish off the centre. Evaluation on $ay$ recovers the source function
at $y$, so transport cannot kill a positive weight.

`realize` now applies `corootFibres` to both steps. This gives the signed
maps defining the path, the image equality and the full-fibre formula.
A signed orthogonal symmetry fixing the split centre pointwise leaves
restriction unchanged. The resulting invariance of each fibre puts its
sum in the split lattice by `InvarianceStatement`. Summing by fibres
puts the total discrepancy there as well. Take these sums as the desired
cocharacters and extend the weight assignment by zero away from the
returning weights.

`classicalWeightPath` applies this calculation to `ClassicalTits.rootAction` and
`ClassicalTits.invariance`.
