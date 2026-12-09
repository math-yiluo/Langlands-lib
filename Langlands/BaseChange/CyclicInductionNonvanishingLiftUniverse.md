# Universe transport for nonvanishing cyclic induction lifts

`CyclicInductionNonvanishingLiftUniverseStatement` changes the upper field
and upper representation universes in
`CyclicInductionGenericUnitaryNonvanishingLiftStatement`. The lower field and
lift carrier universes stay fixed. The local input is the nonvanishing
form of the generic unitary lift used in the trace comparison.

The proof uses a bicontinuous algebra model of the upper field and a small
equivalent realization of the upper representation. Unitarizability
transports through the group and representation equivalences. The
additive character of the model is the pullback along the inverse field
isomorphism. The induced equivalence of Whittaker functionals preserves
genericity.

Apply the nonvanishing lift premise in the model. Restriction of scalars
agrees in the original basis and the transported basis, so the upper
regular support condition is preserved. Transport the matching relation
to the model with the pushforward of the upper Haar measure and identify
the upper character by change of variables. This gives `IsKappaLift`
with the same lower representation, intertwiner and comparison constant.
For each lower Haar measure the regular test with nonzero twisted trace
is the test supplied by the premise.
