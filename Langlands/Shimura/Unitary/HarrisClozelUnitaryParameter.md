# Unramified principal-series parameters for the unitary group

`unitaryTorusVal` restricts the unitary chart valuation to the diagonal torus. It is multiplicative because the torus lies in the Borel. It kills the integral torus and is a left inverse to evaluation of cocharacters at the rational prime.

At an unramified place `exists_unitarySatakeCharacter` realizes every complex character of the unitary level Hecke algebra. Extend it to the group algebra of the unitary cocharacters by `exists_unitarySatake_extension`, then compose the resulting character of the lattice with `unitaryTorusVal`. The left inverse property identifies evaluation at this torus character with the extension on every monomial.

`exists_unitaryPrincipalSeries` applies the argument of `KottwitzSphericalParameterReduction` to the unitary group. Admissibility makes the nonzero space of level vectors finite dimensional. Commutativity gives a common eigenvector, and the previous construction realizes its character on the fixed line of a principal series by `unitarySphericalLine`. The averages of translates of the two eigenvectors have the same scalar, computed by the double coset operator divided by the number of cosets. The average eigenvector subquotient theorem gives the irreducible representation as a quotient of a subrepresentation of that principal series.
