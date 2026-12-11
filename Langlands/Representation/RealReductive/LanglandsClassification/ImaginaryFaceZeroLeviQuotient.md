# The zero Levi quotient at an imaginary face

`GKModule.imaginaryFaceZeroLeviQuotient` applies to an irreducible module
whose ordinary minimal parabolic coinvariants are finite-dimensional and nonzero.
It assumes that all normalized split exponents have nonnegative real part on
the closed minimal chamber. It produces a standard face, a normalized imaginary
split character, and a covariant surjection from ordinary parabolic coinvariants
onto an irreducible zero Levi module. The real parts of the quotient's normalized
minimal exponents are strictly positive on every nonzero vector of its closed
positive chamber.

The proof uses `temperedChamberFace` on the nonempty set of minimal exponents.
The chosen minimal exponent restricts to a nonzero scalar quotient on the face.
Finite generation over the zero Levi enveloping algebra then gives an
irreducible quotient of that scalar quotient. Composing the two quotient maps
preserves the compact and Lie actions and gives the prescribed split action
with the half-sum of roots added. Every minimal exponent of the irreducible
quotient joins with the face character to give an original minimal exponent,
so `temperedChamberFace` gives the strict inequalities.

This is the algebraic quotient step of Borel–Wallach, *Continuous Cohomology,
Discrete Subgroups, and Representations of Reductive Groups*, second edition
(2000), Chapter IV, Lemma 3.5, printed p. 83, using the quotient and exponent
comparison of Lemma 3.4, printed pp. 82–83.
