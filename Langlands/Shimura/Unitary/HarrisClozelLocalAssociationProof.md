# Small-support association at every regular twisted norm

`harrisClozelLocalAssociation` proves `HarrisClozelLocalAssociationStatement`.
For the quasi-split unitary group of a quadratic extension of nonarchimedean
local fields of characteristic zero, fix the two Haar measures and an element
$x_0$ with regular semisimple twisted norm. There is an open neighborhood
of $x_0$ on which **every** supported Schwartz–Bruhat test admits an
associated unitary Schwartz–Bruhat test in the sense of `IsAssociated`.

The source is Clozel, *Représentations galoisiennes associées aux
représentations automorphes autoduales de GL(n)*, Publ. Math. IHÉS 73
(1991), (4.15) on p. 125 and Lemme 4.10 on p. 128, used for Proposition
4.11 on pp. 129–130. The statement page explains how the represented-norm
hypothesis is discharged in this setting. The Lean proof uses the matrix
descent argument of `harrisClozelRegularNormRealization` to obtain the
unitary conjugate directly.

The involution of matrices is linear over the base field, hence continuous
for the finite dimensional module topology. Continuity of the involution
on units composed with inversion follows by checking both coordinates of
the units topology. With the inverse of the conjugator from norm
realization, `RegularSlice.association_of_unitary_conjugate` now applies.
Its proof constructs the neighborhoods using characteristic coefficients
and small square roots, then averages over a compact open subgroup and
compares the two stable sums with their prescribed measures. This argument
uses no hypothesis on representations or traces.
