# Proof of the simultaneous counted comparison

Apply `assemblyResults` to spectral stabilization, the descent hypothesis,
the constituent and realization theorems and `HeckeSpectralLabels.laws`.
Use the resulting spectral identity with `Data.parameters` for the given
labels. The expansion obtained from this application already has the
required `AtParameters` comparison. Level uniqueness gives `Single` and
`HeckeParameterSlice.result` supplies the coefficient comparison.

At each site, take the decomposition, equality of fibres and existence of
a principal matching from the same application of `assemblyResults`.
Choose matchings to obtain the existence assertion. Then work with an
arbitrary such family. Apply `rangeTransfer` using `countedAssembly` and
`discreteRange`, the separation and rigidity of $Y$, the inducing rule of
the given spectra, and the site comparison on the prescribed rows.
Choose the resulting actions simultaneously. In each `CountedConclusion`
the display for `Assembled` is exactly the original site display. Pass
these assemblies to `parameterTrace` with the original comparison and
expansion. This uses the same occurrence models throughout.
