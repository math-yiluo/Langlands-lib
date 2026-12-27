# Finite interpolation on the stable quotient

`Local.Model.sampleClass` puts tests from both sides in the same complex
vector space, the stable quotient of the auxiliary target. It sends a
source test to the transfer of its invariant class and a target test to
the class of the test multiplied by `twistDet`. This is an internal
construction combining the normalization in `ArchCentralDistribution`
with the disjoint union of tests in `ArchCentralProductInterpolation`.
The target summand alone surjects onto the quotient since `twistDet`
is nonzero.

For the chart's fixed measures and the representatives chosen by the model,
`raw_chosen` identifies each raw evaluation on these classes with
the corresponding regular row. On the source side the transfer law
and `row_transferSum` give the two normalization factors. On the
target side linearity and `stable_apply` give the same factors.
Dividing by their product preserves separation of stable classes.

`Local.Model.interpolates` shows that any algebraic linear form on
this quotient gives simultaneous finite interpolation on both sides.
Indeed, a relation on finitely many samples that vanishes on every row
gives a vector annihilated by the chosen separating evaluations. This
vector is zero, so the form respects the relation. The conclusion
follows by `Interpolates.iff_relations`.

With finite-dimensional real model spaces and `FactorLaw`,
`Local.Model.interpolates_iff` also proves the converse and uniqueness.
With the chart's compatible measures fixed, `Transfer.Archimedean.matching`
shows that the source and target sums are independent of the choice
of representatives. Thus `raw_sampleClass` identifies each raw evaluation
with the regular row for every pair of transversals. Changing the
normalization of the quotient measures is outside this assertion.
`Interpolates.existsUnique_linear` chooses a sample over each vector.
On each finite set of vectors the sampled values agree with one linear
combination of rows, which proves additivity and homogeneity. Interpolation
also gives equality of values for samples with identical rows. This makes
the resulting form independent of the choice, and surjectivity gives
uniqueness. The argument imposes no continuity on the form and does not
assert the descent of any particular singular orbital integral.
