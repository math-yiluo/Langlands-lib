# Cuspidal pair growth and the remaining contour identity

`cuspidalPairGrowth F` proves `HasCuspidalPairGrowth F` over a number
field with compact additive adelic quotient. For each pair of cuspidal
operator realizations trivial on the split centre it supplies units at
all infinite places for which the standard normalized block swap has
right quotient growth. The proof takes every unit to be one. The local
estimate itself holds for arbitrary choices of these units.

## The common inversion line

The transposition of two blocks has the single inversion $(0,1)$.
By `placeParameter_sub`, its parameter difference at $s$ equals $s$.
Thus `placeParameter` satisfies `IsCommonInversionLine`. Its dependence
on $s$ is holomorphic by `differentiable_placeParameter`.

At each place and for each section at parameter zero, transport the
section to this line and translate by the block scalar `swapSigns`.
The compact restriction is independent of $s$ by
`compactRestriction_blockScalarTranslation_flatTransport`. This is the
input to the normalized operator in the block swap formula.
`blockSwapArchimedeanQuotientGrowth` applies the real or complex
unnormalized inversion line estimate and the corresponding pair factor
strip bounds to `IsNormalizedPresentationWith.inversionLineGrowth`.
It obtains right quotient growth for the compact evaluation of the
numerator divided by the presentation denominator, for each fixed
compact and Levi argument. For the standard pair the irreducibility
and admissibility hypotheses follow from the real and complex standard
block results applied to the first realization and the dual of the
second. This gives `standardBlockSwapArchimedeanGrowth`.

## Reduction to jumps

`AllRepeatedDatumJumps` quantifies `HasRepeatedDatumJumps` over the
number fields above and all ranks. This is the remaining hypothesis of
`residualSpehDatum_of_growth_and_repeatedJumps` after the growth theorem.
It asks for the interval jump identity for at least three blocks with a
repeated source label, given an inversion continuation for a cuspidal
datum section and a smooth compactly supported test function.
`residualSpehDatum_of_repeatedJumps` deduces the residual Speh datum
statement under precisely this hypothesis. This reduction does not
establish the jump identity.
