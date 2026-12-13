# Radial factors

These estimates concern the explicit factors of `RootData.c`.

`RootData.c_inv` distributes division over the inversion set and identifies the inverse of the spherical factor with `cNum` inverted times `cDen`. This uses totalized division and needs no nonvanishing hypothesis. The formulas are those in `UnramifiedPolynomialIntertwining`, derived from Casselman, *The unramified principal series of p-adic groups I*, Theorem 3.1, printed p. 397.

Since each residue degree is positive and the base cardinality exceeds one, the coefficients multiplying the root parameter in the numerator factors all have norm strictly below one. Thus those factors are nonzero on the closed unit disk, in particular on unitary characters. The finite product varies continuously under pointwise convergence of character values. The radial twist tends pointwise to the original character by continuity of the real exponential. For a positive direction and a positive time, the valuation of each coroot evaluated at the uniformizer gives exactly the corresponding coroot in the lattice. Hence each twisted root parameter at a unitary character has norm strictly below one.

Inside the convergence cone every denominator factor is nonzero as well, since both the parameter and its square have norm below one. This proves `c_ne_zero_inCone`, as required for existence of a normalized self-intertwiner.
