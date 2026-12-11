# Finite interpolation on a real open set

`openSetPolynomialInterpolation` reconstructs each complex polynomial of
bounded total degree from its values at fixed, finitely many nodes in any
nonempty real open set. The reconstruction uses a fixed polynomial for
each node.

The bounded-degree polynomials form a finite-dimensional complex vector
space. Density of the real nonvanishing locus shows that evaluations on
the open set have trivial common kernel. They therefore span the dual
space. A finite subfamily still spans the dual, so its evaluation map has
a linear left inverse. Applying the left inverse to the standard basis
gives the reconstruction polynomials.

This interpolation argument extends the finite sampling used for
polynomial-exponential sums on a line to real coordinate spaces.
