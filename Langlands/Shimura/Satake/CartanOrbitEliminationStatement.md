# Elimination with a twisted coefficient relation

`HasTwistedCoefficients` relates the coefficient at a lattice point to the
coefficient at its translate by a specified unit factor.
`CartanOrbitEliminationStatement` works over a field \(\Omega\).
The Cartan datum `C` supplies a set `C.D` of dominant points and a partial
order `C.le` with finitely many dominant points below each lattice point.
Assume that every lattice point has a dominant translate. Given a set \(S\)
of allowed lattice points, an \(\Omega\)-submodule contains every element
supported in \(S\) satisfying the coefficient relation if it contains such a
triangular element at each dominant point \(\mu\) of \(S\). The triangular
element has nonzero coefficient at \(\mu\) and support dominated by \(\mu\).
Canceling a maximal dominant coefficient strictly shrinks the finite set of
dominant points below the dominant support.

This is the triangular step in the Satake range argument, adapted to the
unnormalized transform, whose coefficients transform by a unit factor.
Allowing \(S\) to be prescribed lets the argument take place on a sublattice
such as the cocharacters of multiplier exponent zero. The origin of the
dominance argument is Cartier, *Representations of \(p\)-adic groups: a survey*,
Corvallis I (1979), §4.2 (printed p. 148).
