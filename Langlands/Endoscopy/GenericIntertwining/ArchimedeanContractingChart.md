# Jacobians and Haar measures in contracting coordinates

Let \(f(a,x)\) be continuously differentiable in both variables and let
\(\delta_t\) be continuous linear automorphisms contracting every vector
to zero as \(t\to+\infty\). Fix \(a\). Suppose \(p(t)\to0\) and
\[
f(p(t),\delta_t x)=\delta_t f(a,x).
\]
Then `det_fderiv_of_contraction` identifies the determinant of the
partial derivative in \(x\) at \((a,x)\) with its value at \((0,0)\).
The derivatives along the contracting path are conjugate by \(\delta_t\).
Their determinants are therefore constant, and continuity gives the
formula in the limit.

When the vector space is finite dimensional, \(f(a,\cdot)\) is bijective
and the derivative at the origin is the identity,
`measurePreserving_of_contraction` applies the change of variables
theorem to preimages of measurable sets. It gives preservation of any
additive Haar measure.

`ContractingChart` models global coordinates for groups such as the
radicals in a Weyl integral. The chart sends zero to the identity, the
group law in the chart is continuously differentiable, and the
contractions respect that law. Apply the Jacobian calculation to the
group law with \(p(t)=\delta_t a\). Left translation by zero in these
coordinates is the identity, so all left translations preserve additive
Haar measure. `ContractingChart.haar` concludes that the pushforward by
the chart is a left Haar measure on the group.
