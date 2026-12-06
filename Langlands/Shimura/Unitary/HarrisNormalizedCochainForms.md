# Forms of relative cochains in the normalized sign frames

Take fixed-level automorphic forms of positive real scalar character
\(\chi\) and a finite-dimensional complex coefficient representation
of the real similitude group with its unitary Lie action. For each sign
\(s\) and finite representative \(g\), restriction of the automorphic
factor to the unitary lattice quotient at \((s.\mathrm{out},g)\) gives an
intertwiner for the unitary relative pair. `normalizedCochainBallForm`
applies the ball form construction to the resulting cochain. The normed
coordinates of the coefficients include the action of the chosen real
sign representative.

On the ball, evaluation of the slice form on tangent lifts is the
evaluation of the automorphic tensor from
`HarrisNormalizedAutomorphicEvaluation`. The finite right level
preserves the evaluation, so `normalizedCochainBallSections` gives
linear descent to the finite right classes. If positive real scalars
act on the coefficients by \(\chi^{-1}\), rational equivariance of
evaluation and the derivative identity for unitary frames show that
the transport of a relative cochain's form is the form at the
translated level point. This gives
`normalizedInvariantCochainForms`.

The chart intertwiner commutes with the Chevalley–Eilenberg
differential. The derivative comparison for the invariant ball forms
therefore identifies the exterior derivative of each slice with the
slice of the relative differential, so the equality also holds on
the descended sections.
