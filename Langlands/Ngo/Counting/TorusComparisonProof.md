# Frobenius evaluation for a torus via the order of first cohomology

`Langlands.Ngo.Counting.torusComparison` proves `TorusComparisonStatement`. The proof uses an order calculation in place of the vanishing theorem cited in Ngô, Lemma 8.2.4, printed p. 143.

* `pointOrbit_locallyConstant` finds a finite extension fixing the affine coordinates of a point and translates the resulting neighbourhood of the identity to each Galois element. This is the finite-coordinate argument of `Langlands.Endoscopy.LocalDuality.ZExtensionRefinementProof` applied to smooth affine groups.
* `cocharacter_finite_locallyConstant` chooses a finite Galois splitting field, embeds it in the separable closure, and transports cocharacters from that field. The lattice is finitely generated and the orbit maps factor through the locally constant restriction to the finite Galois group. The inertia coinvariants inherit finite generation.
* `frobeniusCoinvariants` identifies torsion in the Frobenius coinvariants of `P` with torsion in the full Galois coinvariants of the lattice. `torusDuality` gives finiteness of first cohomology and a bijection from it to the latter torsion group. Composing with the inverse of the first identification proves equality of orders.
* `inertiaCriterion` now gives trivial restriction. `unramifiedComparison` supplies the unique comparison with the prescribed Frobenius evaluation. The composite used to count the classes need not be identified with this last map for the argument to work.
