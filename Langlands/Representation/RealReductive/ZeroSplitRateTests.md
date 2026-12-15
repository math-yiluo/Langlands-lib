# Testing on Cartans of zero split rate

`AdmitsZeroSplitRate` means that the specified infinitesimal character has a
parameter on the theta-stable Cartan whose real part vanishes on its split
subspace. The parameter need not have a nonzero coefficient in a particular
expansion.

For the infinitesimal character attached to a compact Cartan parameter,
`vanishesOnRegularCartan_of_zero_rate_tests` assumes simple exponential
Cartan expansions, polynomial Weyl growth, and matching of the absolute Weyl
numerators. It requires that on each theta-stable Cartan every parameter in
the fiber take real values on the coroots of real root triples. Vanishing
on the regular parts of the Cartans admitting zero split rate then gives
vanishing on the regular part of every theta-stable Cartan.

The argument adapts the chamber and facet proofs of `SingularCartanFacet`
to the linear matching condition of `TemperedSumWallMatching`. If the inverse
Cayley neighbor vanishes, take the zero function on the compact side. On the
split side divide the exponential numerator by the constant relating the
Cartan denominator to the absolute Weyl weight. Uniqueness of one-sided
normal derivatives gives zero derivative for this scaled numerator. Remove
the scale and the generic base-point shift to obtain vanishing of the wall
derivative on a nonempty open set. Apply the chamber result `zero_rate` of
`SingularCartanChamber` to the coefficients grouped by distinct exponent.
A nonzero regular value forces at least one such coefficient to survive.

Induct on the dimension of the split subspace. All inverse neighbors have
smaller dimension. Polar decomposition and transport of the compact Cartan
parameter give the data for the preceding argument, so a nonzero value
would occur on a Cartan covered by the tests.

For a class function and a compact parameter with real coroot values and at
most one singular pair, `eq_zero_of_one_pair_of_weylMatching` reduces global
regular vanishing to the compact Cartan and the one-step tests of
`SingularCartanSupport`. Indeed, on a noncompact Cartan admitting zero rate,
`compact_inverse_of_zero_rate` gives a compact inverse neighbor and the
transported parameter vanishes on its normal. Conjugacy handles the compact
Cartans and moves every regular point to a theta-stable Cartan.
