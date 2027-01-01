# Regrouping the weights of a regular line

`ArthurWeightRefinementStatement` treats the comparison of the regular
Arthur normalizers when a change of Levi splits weight spaces. This is an
internal refinement of the finite comparison used for AGIKMS §6.2.

For two inversion data sets over the same local field and extension,
`X.Refines Y` partitions the weight indices of $X$ into finite families
indexed by the weights of $Y$. For every coarse weight, its Weil–Deligne
pair is equivalent to the direct sum of the pairs in its family. The
shifts in that family must all equal the coarse shift. Empty families are
allowed when the coarse pair is zero. The root labels still correspond by
a bijection preserving their local constants.

If $Y$ realizes a section and lift scalar, so does $X$, using the same
reciprocity family, conditional epsilon system, additive character and
self-dual measure. In particular the fine spectral points at both required
arguments are regular everywhere on the original convergence region.

Two realizations admitting a common refinement therefore have equal lift
scalars and equal reciprocal normalizers on the intersection of their
regions. With nonempty intersection, the radical homomorphism, parabolic
correction and common measure hypotheses of `ArthurInversionLineStatement`
give a quotient map with the prescribed representative formula and the
full `MatchesWeyl` comparison. The common refinement is an input.
