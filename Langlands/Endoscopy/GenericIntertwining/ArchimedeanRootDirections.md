# Restricted root directions for relative Weyl lifts

For a source parabolic pair \(S\) with regular element \(X_S\), normalize
every restricted root by
\[
             \alpha\longmapsto |\alpha(X_S)|^{-1}\alpha.
\]
The evaluation is nonzero by regularity. Each image has absolute value
one at \(X_S\), so proportional images differ at most by sign.
`ParabolicPair.rootDirections` is the resulting finite reduced arrangement.
This reduction is used to count wall crossings only. Inversions for a Weyl
integral are still defined using all the restricted roots.

A lift \(a:S\to P\) determines a chamber by the signs of the normalized
directions on \(a.\mathrm{split}(X_P)\). Transport of roots by the inverse
lift gives regularity of this element. Conversely, every chamber comes
from a lift with representative one and the split data of \(S\).
Indeed, the functional defining the chamber is evaluation at a split
element \(X\) by finite-dimensional duality. No root vanishes at \(X\),
so `ParabolicPair.lexChamber` selects the requested signs.
`WeylLift.labeling` therefore labels the arrangement by all compact lifts
from \(S\), with a label available after every crossing.

`between_iff_noCancellation` relates the reduced arrangement to the
convergence criterion in `ArchimedeanChamber`. A violation of the
criterion gives a root positive at the middle label and negative at both
ends. Its negative gives a direction violating chamber betweenness.
Conversely, the negative of a direction lost at the middle label, after
undoing the normalization and transporting the root, gives such an
inversion.

For adjacent labels, `inversions_of_cross` shows that the direction of
each inverted root must be the one removed by the crossing. Pulling this
common line back to the first label and taking a trace dual gives
`adjacent_traceDual`. The trace dual is nonzero by positivity of the
removed direction at the initial regular element.
