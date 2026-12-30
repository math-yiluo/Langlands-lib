# Sampling of local factors in products at a discrete level

The one-place argument in Arthur, *A stable trace formula III*, §5,
Lemma 5.1 and Corollary 5.2, pp. 63–73, keeps the other factors of the
test fixed while varying a local factor. This module derives a sufficient
condition for the spectral part of the product argument when the varying
factor parametrizes a source component.

`SampledComponent` requires a single transform and orbital spectrum on a
local subspace \(U\), with discrete sampling on every family of global
tests obtained by fixing the other factors. The discrete samples may
depend on those factors. `componentSamples_of_factors` collects this
condition for the subspaces of `ProductConditions`. Its conclusion
`ComponentSamples` supplies the local spectra for both level comparisons
via `ComponentSamples.spectra`.

`sampledComponent_of_source` uses a surjective linear map from \(U\)
onto a source component at one free height. Membership of the image in
the source double-zero space must imply the required local vanishing.
Assume a `SourceLaurentFamily`, the orbital densities at the relevant
central representatives, and for each choice of other factors a family
satisfying `SourceDescent` that agrees with the given variation through
the map.

* `OrbitalSpectrum.pullback` composes the orbital rows and transform
  with the map. The Fourier formulas persist by evaluation, and
  surjectivity lifts a test realizing each invariant multiplier.
* `Sampled.precomp` pulls the samples and all the transfer lifts back by
  precomposition, by induction on `Sampled`. Applying this to the samples
  of `SourceDescent` concludes the proof.

The identification of the product factors and the source data are inputs.
Neither the splitting of local tests nor the existence of the required
transfer families follows from this result.
