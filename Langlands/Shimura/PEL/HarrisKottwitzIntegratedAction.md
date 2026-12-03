# The bounded integrated action of a Harris test function

`RealRepresentation.integratedTestFunction` gives the bounded operator on
the Hilbert space of a Harris real representation whose value on \(x\) is
\(\int f(g)\pi(g)x\,d\mu(g)\) on the norm-one group. It applies to measures
that are finite on compact sets.

The test function is continuous because its smooth extensions in real
coordinates are continuous near every point. The orbit map of each vector
is continuous by the continuity of the action. Their product has compact
support, hence is Bochner integrable. The uniform boundedness theorem
bounds the operator norms of \(\pi(g)\) on the test function support,
since each vector orbit is bounded on that compact set. Integrating the
resulting norm bound proves boundedness of the integrated operator.

`hasTrace_iff_integratedTestFunction` identifies the trace predicate with
trace class and the given trace value for this operator. A witness in the
predicate has the same value on every vector, so it equals the integrated
operator. `testFunction_action_scalar_mul` verifies that the coefficient
character of the test function cancels the inverse central character of
the representation in the integrand.

The integrand and quotient convention are those of R. Kottwitz,
*On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), §§3–4, printed pp. 658–660 (PDF pp. 6–8),
especially equation (4.1).
[Original article](https://doi.org/10.1007/BF02100620)
