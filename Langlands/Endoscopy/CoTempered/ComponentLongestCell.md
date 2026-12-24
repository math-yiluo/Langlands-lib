# The longest stable cell and its extension

This is a step in the component comparison for opposite induction in
AGIKMS Appendix B, in the single-piece setting of Proposition B.3.2(2a).
The argument is internal. In particular it does not assume that Theorem
B.2.3(5) specifies the action of the other component.

`InductionChart.refinedPoint` projects the refined parabolic into the
original Levi. For a stable terminal index `t` there, `directCoefficient_class`
computes the direct coefficient on classes in the source Jacquet module.
The inverse half-modulus of the Jacquet functor cancels the half-modulus
of induction in the Levi by `inducingRepresentation_jacquet_eq`. The
remaining character is the chart character at the projected point.
`presented_longestPiece` records the direct induction presentation using
`longestPiece_eval`, with the specified action on values.

`Support.StableCell.presented_longest` gives the presentation needed in
`StableCell.orbitMatch`. The refined subgroup must be the indicated
preimage of the orbit stabilizer. The inducing representation must be
identified with a character times the source representation pulled back
by `p`. The radical must map onto the source unipotent subgroup on which
the character is trivial. The two projections must agree modulo this
subgroup, and the chart character must equal the product of the relative
Haar factor and the inducing character. Finally the outside action after
the left translation `y` must correspond to the chosen action of `D'.ε`
on the source. These geometric and scalar identities are hypotheses.

The proof uses `presented_of_source`. Congruence of the two projections
suffices since left multiplication by the unipotent subgroup acts trivially
on the classes. The equality on the outside action descends directly to
the quotient by the formula for `valueMap`.
