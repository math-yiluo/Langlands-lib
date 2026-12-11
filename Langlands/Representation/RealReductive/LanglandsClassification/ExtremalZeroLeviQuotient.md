# The irreducible zero Levi quotient at an extremal face

`GKModule.extremalZeroLeviQuotient` implements the algebraic quotient step of
Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of
Reductive Groups*, second edition (2000), Chapter IV, Lemma 3.4, printed
pp. 82–83. The source module is irreducible and its ordinary minimal parabolic
coinvariants are finite-dimensional and nonzero.

The extremal split-character theorem chooses a point in the closed positive
chamber and its standard face. The real part of the resulting normalized split
character on that face is the negative trace pairing with the chosen point.
The scalar quotient for this character is nonzero and finitely generated over
the zero Levi enveloping algebra, so it admits an irreducible zero Levi quotient.
Composing the two quotient maps gives a surjection from the ordinary parabolic
coinvariants that intertwines the compact and Lie actions of the zero Levi.
The split action on the image has the selected character with the half-sum of
roots added back.

Joining an ordinary minimal exponent of the irreducible quotient with the
selected split character yields an ordinary minimal exponent of the source
module. The extremal inequality then gives nonnegative real part for the
quotient exponent on the closed positive chamber of the zero Levi. The
exhaustion argument applies this sign convention with the opposite minimal
parabolic in Borel–Wallach, Chapter IV, Theorem 4.11, printed p. 87.
