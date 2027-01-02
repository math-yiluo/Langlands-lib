# Genuine normalized induction of a Levi summand

`LeviSummand.induced` applies `normalizedHilbertInduction` to the action on a
closed irreducible genuine summand of the adelic Levi quotient. The action is
isometric by `LeviSummand.norm_action`. This construction realizes the
representation whose good-place Hecke action is studied in
`KPLeviInducedTrace`.

`AdelicUnitaryAction.IsGenuine` means that each element of the coefficient
group acts by the trace cover's specified character. For any isometric Levi
representation with this character, `normalizedHilbertInduction_genuine`
applies `normalizedHilbertInduction_central` to the copy of each coefficient
in the covered Levi. Its image is central in the full cover. Thus the modulus
factor is one on it and the scalar is unchanged on induction.
`LeviSummand.induced_coefficient` uses `LeviSummand.action_coefficient` for
the required scalar on the summand.

For a complete inducing space, suppose a linear equivalence to the space of a
`LeviSectionFamily` intertwines the Levi actions along every twisted good-place
embedding outside a uniform exceptional set. Then
`normalizedHilbertInduction_hasDenseSections` uses
`matchesLocalInduction_normalized` and `HilbertCoinduction.hasDenseSections`
to obtain a dense realization by sections smooth at the finite adeles with the
prescribed local covariance. In `LeviSummand.induced_hasDenseSections` the
block shape has at least two blocks. Its `sectionFamily` uses exactly those
restricted actions, so the identity equivalence works, and closedness of the
summand gives completeness. These conclusions concern the individual induced
representation. They do not assert a spectral decomposition or convergence of
a series of traces.
