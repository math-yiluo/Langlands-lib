# Specializing Jacquet relations on the unitary unramified torus

`UnramifiedJacquetSpecialization` states a criterion for vanishing in the
unipotent coinvariants of a family of normalized principal series. The group
is locally compact and second countable. The point Weyl group is finite and
acts faithfully on the valuation lattice. Every compact subset of the
unipotent radical lies in a compact subgroup.

The family has a common open stabilizer. At each group element its value
belongs to `B.laurentRows`, the complex linear span on `B.UnitaryParameters`
of the functions sending a unitary unramified character to its value at a
fixed torus element. These are restrictions of Laurent polynomials because
valuation identifies the torus modulo its level with a free abelian group of
finite rank. Vanishing means membership in the span of the differences
of a vector and a unipotent translate. The criterion requires this at every
character whose Weyl translates are pairwise distinct and concludes it at
every unitary parameter.

This is an internal lemma for an algebraic approach to the Fourier image
in Silberger, *Introduction to harmonic analysis on reductive p-adic groups*
(1979), §5.5.3, Lemma 5.5.3.4, printed pp. 348–349. It addresses the passage
from free orbits to orbits with stabilizers. Compact averaging detects the
relations by finite sums of translates. Modulo the common open stabilizer
there are only countably many sums to test, suggesting Baire category and
analytic continuation on a real vector space of twists. The criterion itself
is stated here without proof.
