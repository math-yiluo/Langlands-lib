# Transport of the projected cuspidal level along a change of height

The theorem `rationalProjectedLevelHeightComparison` proves
`RationalProjectedLevelHeightComparisonStatement`: for two closed matrix
representations `ρ` and `τ` at the same compact open subgroup `K` and
Iwasawa pair, the spans `rationalCuspidalCentralLevelSpan` of the central
integrals of cuspidal Schwartz functions at the level subgroup `H`, with
the given central measure and character, are equal as submodules of the
function space.

`exists_one_add_rationalHeight_le` bounds one plus each height by a
constant times one plus the other height, using the closedness of the
other representation. The private lemma `nu_finite_of_closedHeight` feeds
this bound, with a nonnegative constant, to
`all_nu_lt_top_of_one_add_height_le_mul`: finiteness of every seminorm
`nu` of a function for one height gives it for the other. Applying this in
both directions at each compact open level, through
`mem_levelSubmodule_iff`, identifies the two `schwartzSubmodule`s of the
ambient function space. `Space.equivOfSubmoduleEq` then gives a linear
equivalence of the two Schwartz spaces that preserves function values.

Membership in `rationalCuspidalLevel` is cuspidality, a condition on the
function's values, together with bi-invariance under `H`, also a condition
on its values. The private lemma `projectedLevel_height_preserved`
therefore shows that two Schwartz functions for the two heights with the
same values lie in the cuspidal levels together. In each direction the
equivalence carries a cuspidal level function whose central integral is a
given element of `rationalCuspidalCentralLevelImage` (an image under
`schwartzCentralIntegralImage`) to a cuspidal level function with the same
values, and hence the same central integral. The two images are equal, and so are
their linear spans.

[Waldspurger (2003), I.1, III.6 and VIII.4, printed pp. 242, 271–272 and 327–328](https://doi.org/10.1017/S1474748003000082)
