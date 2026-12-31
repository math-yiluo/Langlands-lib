# Matching the complex wall after a split refinement

`PinnedPath.complex_matches_of_diagonal` derives the affine position
comparison for a coarse complex wall and a refinement with full split
centre. The fine spectrum uses the angular part of the fine Weil
parameter. The coarse spectrum uses the original coarse parameter.
Both parameters are bounded with split action and trivial twist.
Both spectra start with the same additive character scale \(u\in\mathbb C^\times\)
and positive volume \(m\). The conclusion `MatchesPositions` compares
the **standardized** fine spectrum with the \(\delta\) block of the
standardized coarse spectrum. Standardization sets the scale and volume
to one, retaining the axes, grades and Weil blocks. It is a separate
operation from passing to the angular part of the fine parameter.

## Inputs

The fine pinned path \(Z\) includes standardness of the fine source Levi.
The coarse source Levi \(C\) must also be standard, with dominant level
and descent of the positive system and level. The fine and coarse data
\(H,J\) each include simultaneous weight and folded paths. The coarse
relative grading \(D\) on the weight path of \(J\) crosses just one
direction \(\delta\). Both paths use the same first signed Weyl element \(p\),
relative for both pairs of Levis. The fine lift has the representative
of the wall lift, which transports the inner regular elements as in
`refinedDirections_eq`. The fine path has `RootModel.EvenEntries`.

`Parameter.RefinesDiagonal` requires a triangularization in the coarse
Levi at each Weil element, with torus coordinates equal to the
determinants of the fine coordinate blocks. The triangularization need
not be chosen simultaneously. `RefinesDiagonal.values` takes products
of integer powers to read off the fine parameter's `rootValue` on
each lattice element. Over a full split centre these values form the
multiplicative function `rootCharacter`.

Write \(r(\alpha)\) for the coarse degree at the restriction of an
absolute coroot. `ComplexCoordinates` on each crossed line requires
that its fine split matrix have components
\((Y,2r(\alpha)H_0)\) under the refinement equivalence and that the
fine root value at \(\exp(t)\) be \(\exp(t x(Y))\). Here \(x\) is the
inner induction parameter and \(H_0\) is the specified outer vector.

## Proof

The single-character theorem on the full split centre and the
determinant calculation identify the fine root character with a
complex Weil character. Its values on the unit circle are \(z^k\).
The position with angular type \(|k|\), slope \(r(\alpha)\) and offset
\(x(Y)/2\) therefore passes both `ReadsComplex` and `OnCoroot`.

Choose representatives for the refined directions by `exists_lineIndex`.
The identification of these directions with fine crossings and
`lineIndex_unique` let the chosen positions test every representative
required by `complex_matches`. For the coarse expansion, apply
`diagonalTrace_crossed` and then `sum_crossedLines`. The torus values
in this sum agree with the fine root characters by the diagonal
hypothesis, while the degrees are still the coarse degrees.
`RelativeGrading.complex_expansion` now gives the positions with
multiplicity in the order required by `MatchesPositions`.
