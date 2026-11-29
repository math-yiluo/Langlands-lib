# Regular orbital density for a compact conjugation quotient

Let \(A\) be a finite-dimensional semisimple algebra over a
nonarchimedean local field of characteristic zero. Equip \(A\) with
its module topology and \(A^\times\) with its Borel structure. Suppose
a closed subgroup \(Z\le A^\times\) acts trivially on \(A\) by conjugation
and \(Z\backslash A^\times\) is compact. Then any Schwartz–Bruhat test
whose regular orbital integrals vanish for all compatible convergent
quotient measures is annihilated by every conjugation-invariant
distribution. `compactQuotientOrbitalDensity` proves this case of
Harish-Chandra's Theorem 3.1 with independent field and algebra universes.

A compact set of representatives of \(Z\backslash A^\times\) realizes
all conjugates of a test. Local constancy near the identity holds
uniformly on its compact support, for conjugation and its inverse.
The test therefore has finitely many distinct conjugates. Their sum
is invariant and every invariant distribution evaluates the sum as
a positive integer times its value on the original test.

The quotient by each orbit stabilizer is compact since that stabilizer
contains \(Z\). A compatible quotient measure exists and is finite
and nonzero, so all tests have absolutely convergent orbital integrals.
The orbital integral of the invariant sum is the total quotient mass
times its value at the orbit parameter. Vanishing and density of the
regular set force this sum to be zero.

`divisionAlgebraRegularOrbitalDensity` applies the criterion to a
division algebra in the same universe as the field. It uses the
compactness of division units modulo the center and the fact that
all nonzero elements of a division algebra are units.

Harish-Chandra states the density result in *Admissible invariant
distributions on reductive p-adic groups* (1999), Theorem 3.1,
printed p. 17. The proof here uses compactness to average tests
by a finite sum.
