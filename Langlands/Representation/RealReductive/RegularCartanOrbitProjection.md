# Weyl orbit projection on a regular Cartan slice

`cartanSliceParameterCharacter` transports the highest-weight parameter
character of the chart Lie algebra to the enveloping center of the group
Lie algebra. Since `LieEnvelopingEquiv.center` is surjective, equality
of the transported characters is equivalent to equality on the chart
center. Thus `highestWeightParameterCharacter_eq_iff` gives a Weyl orbit
test on the dual of the chart Cartan.

`cartanSliceHighestWeightCharacter_eq_parameter` identifies the character
in the regular Cartan tensor projection with the parameter character at
$\nu+\rho$. Both sides compute the same central scalar on a Verma module,
by `cartanSliceHighestWeightCharacter_eq_verma` and
`highestWeightParameterCharacter_eq_verma`. Any Cartan weight basis can
be used for the half sum at the given real regular chamber element.

Consequently, a numerator exponent $\Lambda-\rho$ shifted by a tensor
weight $\mu$ has the character of $\Lambda'$ exactly when some element
of the root reflection group sends $\Lambda+\mu$ to $\Lambda'$. This is
`cartanSliceHighestWeightCharacter_shift_eq_iff`. It does not require the
parameter to be regular or the translating Weyl element to be unique.
