# The extremal eigenspace for a regular diagonal grading

The diagonal entries \(c_{ip}\) order the roots at each factor of a
product of complex general linear Lie algebras. The matrix unit \(E_{pq}\)
in factor \(i\) has adjoint grade \(c_{ip}-c_{iq}\). A highest weight vector
for this order is killed by positive-grade matrix units, and every
diagonal matrix acts on it by the pairing with its weight.

The proof orders the matrix-unit basis by grade and applies the
cyclic highest-weight calculation in `HighestWeightCyclicIntertwiner`.
In an irreducible representation the nonzero highest weight vector
generates the whole space. The eigenspace at its eigenvalue is its line,
and every eigenspace at an eigenvalue with greater real part is zero.

This is the highest-weight bound on the finite-dimensional factor
in the exterior-tensor comparison of Borel and Wallach,
*Continuous Cohomology, Discrete Subgroups, and Representations of
Reductive Groups*, 2nd ed., II.5.3, printed p. 41, evaluated on a
regular diagonal grading in the specified chamber.
