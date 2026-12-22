# Counted spectra on a family of simple endoscopic groups

`HeckeSystem.SimpleFamily.Resolutions` collects a `CountedDiscreteSpectrum`
on each of the simple groups for the canonical right action used by
`HeckeDiscrete`. Each resolution comes with its own choice of smooth relative
dimension and frame. The construction specializes the single-group results of
`HeckeTraceClass`, `HeckeFiniteMultiplicity` and `HeckeSpectralWindow` to the
family in `HeckeWeights`.

At any radius and transferred label, `traceable` applies
`HeckeDiscrete.operator_traceClass` to the corresponding compression on
each group. `finiteMultiplicity` applies `finiteDimensional_multSpace`
to every constituent of the selected fibre.

`SpectralBounds` asks that for each group and each Hecke bound there be a
compact open level and a bound on the modulus of an elliptic eigenvalue
detecting each contributing constituent in its chosen irreducible copy.
These choices are uniform in the test within that bound. By
`exists_character_support`, a single finite subset of the fibre suffices for
all those tests. Restriction to the symmetric tests gives `bounded`.

`characterInputs` uses these deductions only at nonnegative radii and labels
outside the parameter image, as required by `HeckePreliminary`. It assumes
spectral bounds and isolation for every choice of models there.
For one such fibre `empty_of_offImage` also gives a direct implication
using just one isolating choice. It converts the vanishing `HasSum` in
`OffImage` to the equality of sums used by `HeckeWeightsStatement`.
Assuming that statement and its multiplicity, leading orbit sum and
positivity inputs, the result is emptiness of each simple fibre and
vanishing of all its compression traces.

This argument assumes the counted resolutions and leaves the relation
between radius, compact types and eigenvalues in `SpectralBounds`.
