# Cartan and regular tests in a single family

`KPArchRadial.SectionTestIndex r` indexes paired local tests in rank $r+1$.
The index `none` selects the Cartan tests for the prescribed dominant
exponents. An index `some a` selects the two linear combinations of regular
cell tests with the same finitely supported vector of coefficients on
strict weights. `sectionLinearFamily` and `sectionCoverFamily` implement
these choices.

Every covered member is anti-genuine, by the anti-genuine projection for
the Cartan member and the transformation law for the interpolated tests.
Under the hypotheses of `kpSectionInterpolatedTest_match`, including the
torus pairing and normalized splitting conditions, `sectionFamily_match`
gives orbital matching for every `some a`.

Each family admits a single identity neighborhood fixing all its tests by
right translation. For the regular combinations use the common congruence
subgroup on the linear side and its lift on the cover. Intersect this
subgroup with the neighborhood obtained from compact support and local
constancy of the Cartan test.

`sectionFamily_compare` applies the spectral replacement principle to two
families of quotient tests indexed by `SectionTestIndex r` and a moment
number. It assumes `HasOperatorMoments` for both, finite dependence of the
spectral functions on the corresponding local character distributions,
and the local hypotheses of `sectionCartanReplacement`. If the quotient
traces agree up to a fixed scalar for every `some a` at all moments, the
theorem supplies traces at `none` and moment zero with the same relation.
Indeed `sectionCartanReplacement` applies with comparison set the range of
`some`. The conclusion then follows from `HasOperatorMoments.compare`.
