# Split dilations and the exponential on the inversion space

Let \(w:P\to Q\) be a Weyl lift. Its target inversion space
`w.reverseSpace` is the intersection of the target nilradical with the
transported opposite source nilradical. The corresponding intersection
inside the target radical is `w.complement`.

The adjoint action `reverseSplitAd` of the target split torus restricts to
this vector space. Indeed `reverseSpace_eq_biSup` describes it as a
sum of root spaces and the split action preserves each summand. Acting
by the negative of the split argument gives the inverse. Along the
negative regular ray the action contracts every vector to zero. To
prove this, embed the space in the target nilradical by `reverseInclusion`
and use contraction of the split flow in the nilradical exponential chart.

The restriction `reverseExpHomeomorph` identifies the inversion space
with the complement. Conjugating the exponential by the inverse lift
gives the exponential of a vector in the opposite nilradical. Conversely,
conjugating the opposite contraction back to the target shows that
every nonzero root coordinate of the logarithm belongs to a root
reversed by the inverse lift. Expanding the logarithm in the target
root basis gives membership in the indicated sum. Continuity in both
directions follows by restriction of `nilradicalExpHomeomorph`.
The restricted exponential takes the split action to conjugation by
the corresponding torus element.
