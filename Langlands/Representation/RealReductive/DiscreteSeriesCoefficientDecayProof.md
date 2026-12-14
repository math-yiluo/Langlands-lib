# Decay of discrete series coefficients

`discreteSeriesCoefficientDecay` proves `DiscreteSeriesCoefficientDecayStatement` for a
linear real reductive group of inner type. The proof follows the coefficient argument
of [the decay reduction](DiscreteSeriesCoefficientDecayReduction.md). It obtains the
infinitesimal character of the given representation directly from
`discreteSeriesInfinitesimalCharacterReduction` and `irreducibleAdmissibleCharacters`.
This avoids any need to characterize groups that admit discrete series.

The representation is irreducible, unitary on the zero group and scalar on the split
component, so `isAdmissibleLC_of_isUnitaryOnZeroGroup` gives admissibility. Hence the
second compact-finite vector is smooth and belongs to the Harish-Chandra space.
The infinitesimal character implies that the centre of the enveloping algebra acts
by scalars, giving the required finiteness for this vector. The maximal compact
subgroup lies in the zero group, so its action is unitary. Square integrability of
the coefficient is part of the discrete series hypothesis. With these inputs
`squareIntegrableCoefficientDecay` gives the order-zero estimate at every nonnegative
real exponent and for the specified Iwasawa coordinates.

See Harish-Chandra, *Discrete Series for Semisimple Lie Groups II* (1966), §9, p. 19,
for the Schwartz estimates and §33, Lemma 65 and Corollary 1, p. 77, for the
square-integrable case. The Lean proof uses the order-zero bound on the zero group.
