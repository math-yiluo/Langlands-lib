# The collision derivative of the unitary Vandermonde product

Let \(V\) be the Vandermonde in angle coordinates from `UnitaryCartan`. At
\(\theta_0\), let \(m\) be the number of pairs of equal eigenvalues within the
same unitary factor, with each pair counted once. The collision derivative
evaluates the \(m\)-th Fréchet derivative in the associated root directions.

The proof of `iteratedFDeriv_vandermonde_eq_zero_of_lt` splits the product
defining \(V\) into the \(m\) vanishing differences and the remaining factors.
An induction using the Leibniz norm bound gives vanishing below order \(m\)
for the first product. The same bound transfers the vanishing to \(V\).
At order \(m\), `collisionDerivative_vandermonde_mul` gives the Leibniz identity for a factor smooth at the collision point. Specializing to a globally smooth factor gives `unitaryCollisionLeibniz`.
`continuous_collisionDerivative` uses continuity of the iterated derivative
of a smooth function and evaluation on a fixed tuple of directions.

For `value_eq_of_tendsto_collisionDerivative`, a nonzero collision derivative
of \(V\) forces \(\theta_0\) to lie in the closure of the regular locus. On that
open locus the prescribed numerator agrees locally with \(VF\), so their
collision derivatives agree there. Uniqueness of the limit and cancellation
of the nonzero derivative of \(V\) identify \(F(\theta_0)\).

This product calculation gives the Leibniz step in the passage from a
derivative limit for the normalized orbital integral to its singular value
in Shelstad's *Orbital integrals, endoscopic groups and L-indistinguishability
for real groups* (1983), Lemma 2.9.3, pp. 2.20–2.22.
