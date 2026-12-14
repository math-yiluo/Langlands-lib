# Linear character distributions in completion coordinates

`kpLinearCompletionChart` composes the group scheme matrix chart at a
finite place with the entrywise change of completion given by a
bicontinuous field isomorphism. For the completion defined by the place
absolute value, `kpLinearCompletionHaar` pushes forward the measure giving
the integral subgroup volume one, and `kpLinearCompletionTests` pulls back
the specified matrix tests. Its zero entries outside the finite set are
ignored in the restricted product.

For an irreducible smooth local component in the sense of
`IsCuspidalRealizationLocalComponent`, take the nonzero intertwiner into
the cuspidal realization and compose it with the injective form-class map
into the canonical Hilbert space. The image lies in the realization
closure. Its local isotypy identifies the component in the group scheme
chart with the factor chosen by `kpLinearFactors`, including at ramified
places. This proves `kpLinearFactors_equiv` without using the spanning
clause of the component hypothesis.

For an admissible irreducible representation in completion coordinates,
`kpLinearFactors_distribution` applies equivalence invariance of the
character and the change of variables `BaseChange.distribution_comp_equiv`.
Substitution in the normalized trace formula gives
`kpLinearRestrictedWeight_completion` for every family of such components
at the displayed places. It assumes an attached spectral system whose
exceptional set lies in the displayed set and makes no unramifiedness
assumption at the displayed places themselves.
