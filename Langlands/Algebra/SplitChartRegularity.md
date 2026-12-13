# Separability in a full matrix splitting chart

`separable_charpoly_of_splittingChart` applies to an element with a
separable annihilating polynomial and a commutative centralizer. It
extends the matrix chart to an algebraic closure, where the annihilator
makes the matrix operator semisimple. An eigenbasis comes from the span of
the eigenspaces.

The centralizer remains commutative after scalar extension by
`baseChangeElementCentralizer`. If two eigenvalues coincide, the opposite
matrix units on their indices commute with the diagonal matrix and have
distinct products. Commutativity therefore forces all eigenvalues to be
distinct. The diagonal characteristic polynomial is separable, and
separability descends to the splitting field.
