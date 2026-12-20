# Finiteness of the character action and uniform denominators

For a chart realizing a common transport table, `WeightImageStatement`
asserts that the range of its character action is the carrier of a finite
subgroup of the integral automorphisms of the **full** character lattice.
This conclusion concerns characters, including those along the centre.

`DenominatorStatement` asserts that for any tame coordinate map attached
to such a realization there is a positive integer $e$ prime to the residue
characteristic with the following properties.

* Every shift of a root line under a tame operator belongs to
  $\frac1e\mathbb Z$.
* Every finite valuation of a character evaluation of the toral coordinate
  or of a root coordinate of a rational Lie vector belongs to that same
  subgroup.

The vector, root, character and operator may vary after $e$ is fixed.
Vanishing coefficients have valuation infinity and impose no condition.
The integer can depend on the realization. For two realizations the
product of their denominators works for both. These are statements only.

## Origin

These are auxiliary finiteness statements for using the rational cuts of
Waldspurger, `waldspurger-endoscopie-changement-caracteristique-preprint`,
§§2.2–2.4 in the normalizer coordinates of
`waldspurger-2009-changement-integrales-ponderees`, §§1.2–1.5. The
character action comes from a geometric torus with a finite splitting
field. The uniform denominator is motivated by choosing a finite basis
of the rational Lie algebra. Its finitely many coordinates on a character
basis and the root lines lie in a single tame stage. Linear combinations
with base-field coefficients remain in that stage. The geometric root
vectors have finite Galois orbits, giving only finitely many additional
scalar valuations. The statement isolates this discreteness independently
of the subsequent geometry of the cuts.
