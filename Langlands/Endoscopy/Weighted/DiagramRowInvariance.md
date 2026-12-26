# Invariance of the numerical data for signed words

The argument functions in the normalizer comparison for
Mœglin–Waldspurger I.6.3(13) use three numerical data at each positive
direction. `PinnedArgument.Row.Reads` records the multipliability flag,
the scale obtained from the fibre length and the geometric value, and
the adjustment obtained from the dual value. The lemma `Reads.eq`
shows that only the two sign tests on the dual value and the negative
sign test on the geometric value are needed, besides the length and
multipliability.

`DiagramRootSymmetry.Lifts` requires a permutation of the absolute
roots inducing each action on the restrictions. For the signed inverse
image of a positive root, `fibre_back` composes such a permutation
with opposition if the sign changes. This bijection preserves the
conditions for lifting the restriction and its double, giving equality
of the fibre lengths and equivalence of multipliability.

`RootSigns.Coordinates.test_back` treats a point fixed modulo the
differential of the torus complex. Root evaluation kills that
differential. Consequently a test against a scalar fixed by both
inversion and the scalar action is unchanged on the signed inverse
image. `rows_back` applies this result to the two point coordinates
and combines it with `fibre_back` to obtain the row invariance required
by the signed cycles.
