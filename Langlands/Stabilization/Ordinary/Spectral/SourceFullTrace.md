# From compact height representatives to full spectral rows

In *A stable trace formula III. Proof of the main theorems*, §5,
pp. 62–65, Arthur uses the support of a spectral transform and the
equivariance of its values on a fixed height class. This module relates
both operations to distributions on the ordinary local group.

Take a compact modulo centre source test with prescribed central
character. `sourceRepresentativeTest` sums one Schwartz–Bruhat slice
for each height class using the chosen lift of that class. A nonzero
slice requires a class meeting the support, and
`finite_sourceHeightClasses` makes the sum finite for each test.
Additivity and homogeneity follow by distributing this sum. The dual
map `fullSourceRow` evaluates a distribution on that compact test.
Precomposing the row with a class cut just evaluates the distribution
on that class's slice, by `sourceClassSlice_cut`.

`sourceDistributionTwist` precomposes a distribution with multiplication
by a character pulled back from the height quotient. On the slice at
\(q\) this contributes \(\chi(q)\). Summation gives `fullSourceRow_twist`.
For a test supported on \(q\), the multiplier itself acts by this scalar,
which gives `fullSourceRow_twist_of_support`. This includes the
equivariance on p. 65 whenever the exponential descends to the quotient.
By linearity, stability of the span of the outside distributions under
unitary twists implies `SourceTwistStable` for their rows.

For the character distribution of an admissible representation,
`sourceDistributionTwist_character` identifies this action with
twisting the representation, by the character identity for the identity
intertwiner. If the representation acts on the prescribed central subgroup
by the specified character, `fullSourceRow_character_lift` allows any
section of the height projection in the sum, by lift independence term
by term. The construction uses the Haar measure in the source datum on
the group. It does not assert a quotient measure normalization or a
Paley–Wiener theorem for a particular family of representations.
