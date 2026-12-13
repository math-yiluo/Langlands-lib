# Extension by the quadratic coefficient algebra

For the unitary specialization of the similitude comparison in Clozel
(1990), §6.1, pp. 282–285, the scalar extension is the quadratic étale
coefficient algebra itself. `QuadraticUnitaryCoordinates` records a unitary
matrix model in the standard antidiagonal form, with unramified coefficient
fields over the local base field $F$, a closed scalar embedding and a cyclic
algebra structure of degree two on their product $M$. The generator $σ$
agrees with the given coefficient conjugation. This includes exchanged
factors as well as a quadratic field.

`QuadraticUnitaryCoordinates.datum` constructs an `UnramifiedSimilitudeDatum`
from these hypotheses. The base scalar homomorphism has fixed image by
cyclicity. On the extension side `double` has two copies of each original
field, with the original form on both. The involution exchanges copies and
applies the original conjugation. Thus it has no fixed index, and its fixed
algebra consists exactly of the pairs $(s,σ(s))$. Projection onto the first
copy gives a continuous left inverse for both this scalar embedding and the
diagonal embedding of the old coefficients.

The tensor isomorphism sends $s\otimes m$ to $(sm,σ(s)m)$. The proof
identifies the algebra structure induced from the base scalar map with the
coefficient algebra via an algebra equivalence, commutes the tensor factors
and uses `IsCyclicAlgebra.cyclicTensorEquiv`. In these coordinates the
cyclic action exchanges the copies. `coefficientAction_apply` verifies this
on pure tensors by involutivity and extends it by addition.
