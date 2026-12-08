# Inversion of the normalized swap on `GL₂(ℂ)`

`ComplexRankOneInverseStatement` is the involution case of the normalized
cocycle for two irreducible admissible `GL₁(ℂ)` blocks. For every additive
scale and every choice of normalized presentations, the two successive
swaps agree with the presentation of the identity after clearing
denominators. This is the rank-two case of the composition formula in
Mœglin–Waldspurger, §I.1(1), printed p. 607. [Le spectre résiduel de GL(n)](https://www.numdam.org/articles/10.24033/asens.1595/)

Each block has a singleton character parameter. Uniqueness of the
Langlands parameter identifies the normalizing factors in the two
presentations with the factors for those characters. On the common
regular locus of the presentations and their unnormalized witnesses,
restrict to parameters with nonreal effective exponent difference.
This open set is nonempty because the denominators are nonzero entire
functions.

On this set `complexRankOneNormalization` evaluates each swap on a
compact row vector. The scalar in the second direction is reciprocal
to the first by `complexRankOneNormalizedRowScalar_swap`. Compact
restriction determines the vector, so the two swaps fix a nonzero
vector. The induction is irreducible by
`complexGLTwoUnlinkedIrreducible` because the effective exponent
difference is nonreal. The difference between the composite and the
identity has an invariant kernel containing that vector, so the
kernel is the whole induction.

`MeromorphicFamily.compPermuted` gives a presentation of the composite.
`MeromorphicFamily.weighted_num_eq_of_nonempty_open` extends the
agreement with the identity presentation to the cleared composition
identity on the full parameter space.
