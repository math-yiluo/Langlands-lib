# Local constancy of the cutoff on the Cartan

`unitaryLieCartanCutoffTrace` evaluates the chamber cutoff transform at
the negative-trace covector of an imaginary diagonal. If the source
chamber meets the positive angles, `eventuallyEq_unitaryLieCartanCutoffTrace`
shows that this function is constant in a neighborhood of each regular
angle whose negative-trace covector belongs to `unitaryLiePositiveDualCone`.

Let \(d\) be `unitaryLieCollisionDegree`. Both the cutoff multiplied by the
linear Vandermonde and the Vandermonde itself satisfy the equations of the
Cartan characteristic ideal. Each coordinate component of a derivative of
order \(d+1\) is the action of a homogeneous monomial symbol of degree \(d+1\).
These symbols belong to the ideal, so both order-\(d\) derivatives are
locally constant. In degree \(d\), the remainder theorem reduces each
coordinate component to a multiple of the action of `unitaryCartanTopSymbol`.
This makes the two order-\(d\) derivatives proportional wherever that
derivative of the Vandermonde is nonzero.

Both functions are homogeneous of degree \(d\) under positive dilations.
Differentiation along the ray through the evaluation point gives \(d!\)
times the function value. For the Vandermonde this is nonzero at every
regular angle. The same proportionality therefore holds for the function
values throughout a neighborhood, where the order-\(d\) derivatives are
constant. Cancelling the Vandermonde gives the cutoff constancy.
