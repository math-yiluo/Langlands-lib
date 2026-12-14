# Generic unitary κ-lifts with nonvanishing twisted trace

`cyclicInductionGenericUnitaryNonvanishingLift` proves
`CyclicInductionGenericUnitaryNonvanishingLiftStatement` by applying
`cyclicInductionGenericUnitaryNonvanishingLift_of_inputs` to four theorems.
`Classification.localFieldUnitaryGenericExhaustion` places the square-integrable
blocks in `Type (max v uW)`, so the proof specializes both
`cyclicInductionDiscreteSeriesLift` and `cyclicInductionInducedLift` at
`u, v, uV, max v uW`. The lift lives in `Type (max u uV)`, as required by
`inducedKappaTwistedCharacterNonvanishing` at `u, uV`.

The exhaustion realizes the given representation as normalized induction of
real power twists of square-integrable blocks. The reduction chooses sign
eigenvectors for the block transfer factors and relates their product to the
prescribed `e₀` by an element of `Fˣ`. It lifts each block using the given
basis and applies `IsKappaLift.realPowerTwist` with the corresponding exponent.
The induced lift identity then gives a lift for the normalized induction,
which the reduction transports along the exhaustion equivalence.

The twisted blocks on the lift side remain irreducible. This lets the reduction
apply the induced twisted-character theorem even if the full induction is
reducible. For each Haar measure it gives a Schwartz–Bruhat function supported
on the regular semisimple set with nonzero twisted trace for the same induced
operator.
