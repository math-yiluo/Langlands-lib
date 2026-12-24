# Sign cocycles in continuous cohomology

This is the cohomological calculation behind (3) and property (4) in
Kottwitz, *Sign changes in harmonic analysis on reductive groups* (1983),
p. 292. For a Galois extension $\Omega/F$, include the two signs in
$\Omega^\times$ by the integer map, written additively in the coefficient
module. In characteristic two this map sends both signs to one. For a
separable closure in characteristic zero the degree two group is the
Brauer group used in the sign construction.

`RepresentsSign` requires a continuous two-cocycle with the prescribed
values in these coefficients which projects to the specified class.
For a locally constant two-cocycle of signs with trivial action there is
a unique such class. Doubling kills it and a constant cocycle of value
one gives zero.

The second extension is also Galois. Assume a continuous homomorphism
between the Galois groups and an equivariant coefficient morphism that
preserves the images of signs. Suppose the second sign function is the
pullback of the first times the coboundary of a locally constant sign
cochain. Every class represented by that function is the image of the
original class. This gives the restriction calculation needed for the
embeddings of a global closure into the local closures.
