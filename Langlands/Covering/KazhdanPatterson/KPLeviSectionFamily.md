# Coefficient spaces of proper Levi sections

`LeviSectionFamily` records the block shape, a complex coefficient space,
the actions of the local Levi preimages and the parameters for normalized
induction. The field `localAction` records `LocalSectionAction` for each
place. It states the `SectionLaw` of right invariance and both convolution
identities under the place, rank and Mezo hypotheses.

`LeviSummand.sectionFamily` uses the twisted Levi embeddings for
these actions and `LeviSummand.parameters` for the parameter at each place.
`IsDiscreteProper` requires equality with the family built from one genuine
discrete summand of a Levi with at least two blocks.

`IsFixedSection` is `IsKPLeviFixedSection` for this data. For a discrete
proper family, `localAction` is proved at construction from the
summand. `AdelicUnitaryAction.fixed_rightAt` and `LeviSummand.integralAt`
then give right level invariance and both scalar convolution identities at
a tame place with uniform levels, under the first Mezo assumption and the
rank bound. For the same family, `leviParameter` transfers the factorization
result of `LeviSummand.leviParameter` outside any finite set, with its
compactness and completion hypotheses. These facts allow the local action
and parameter to be used independently of a choice of realization of the
sections in a Hilbert space.
