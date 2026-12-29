# A measured rational term in the original coordinates

For an ambient orbital label and one bounded representative of its
rational fibre, `MeasuredOrbit` records the global descendant, its
test space, distribution basis and coefficient family, and the local
hypotheses `MeasuredBlock`. This construction computes the inner
term of Arthur, *A stable trace formula II. Global descent formulas*,
§1, (1.4), and its endoscopic counterpart in §2, (2.8). It uses the
orbital measures, raw projection and coefficient normalizations of
*A stable trace formula I. General expansions*, §1, (1.4), §2,
(2.4)–(2.6), and §§5 and 7.

`value` and `endoscopicValue` use the original coordinates. For each
unipotent label, multiply its coefficient by the scalar relating its
transport to the ambient orbital distribution, using zero if there
is no match on that line. Sum with the rational component denominator
of `lineOrbitSum`. The outer indicator is separate.

Choose regularity-preserving scales \(s\) on the descendant and \(w\)
on the ambient group giving `BlockInput` on the selected block.
`MeasuredBlock.normalize` supplies such choices. `block` constructs
the rational block with the rescaled descendant coefficients. For
every matching unipotent coordinate the new transported vector equals
the original ambient orbital vector multiplied by \(w_a\), the scale
at the chosen label. The change of coordinates for `lineOrbitSum`
therefore expresses each original value as \(w_a\) times the usual
normalized component orbit sum in the chosen block.

For the invariant coefficient, assume elliptic support and
admissibility of the ambient inputs, raw projection when the label is
elliptic, complete realized rows in the chosen block, hyperspecial
levels outside \(S\) and containment of the integral levels almost
everywhere in the chosen component. Rescaling the ambient label
multiplies each row mass and hence the whole rational fibre mass by
\(w_a^{-1}\), including the extension by zero off the elliptic domain.
`RawInvariant.fibreValue_of_block` identifies the new mass with the
new normalized component sum. Cancelling the inverse factors gives
`MeasuredOrbit.fibreValue` in the original coordinates. No equality
of invariant and endoscopic coefficients is assumed or proved here.
