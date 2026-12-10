# Scaling a generic root arc

The generic arc has independent variables as its Cartan coordinates and the
formal parameter times independent variables as its root coordinates. Its
constant coefficient is the generic Cartan point. Once the root columns of
the chart have unit entries, the full chart determines unique formal
parameters with zero constant terms.

Applying a coefficient ring homomorphism sends the base, arc, inverse chart
equations, and slice evaluation to the corresponding expressions over the
new coefficient ring.

Multiplying all variables by two multiplies the base and arc by two. The
scaled inverse retains the exponential parameters and doubles the
coordinates that translate the Cartan slice. Uniqueness identifies this
inverse with the image of the original inverse under the coefficient
endomorphism. Evaluating a homogeneous polynomial of degree \(d\) on the
scaled slice multiplies its value by \(2^d\).

Multiplying the root variables by two fixes the base. On the arc it agrees
with replacing the formal parameter by twice itself. Both transformations
preserve the ordered matrix product and lead to the same inverse parameters,
so they also agree on the polynomial evaluated on the Cartan slice. These
two identities give the grading input for polynomial reconstruction in
Chevalley restriction.
