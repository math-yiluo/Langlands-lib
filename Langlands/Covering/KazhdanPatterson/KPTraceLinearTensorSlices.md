# Cuspidal slices of a linear restricted tensor

`kpTraceLinearSupercusp` is `IsGLSupercuspForm` with the Borel measurable structure on the local general linear group. For a continuous compactly supported test the condition implies `HasVanishingConstantTerms`. Each map from a unipotent radical given by inclusion and two-sided translation is a closed embedding. Pulling the test back therefore gives the compact support and integrability required in the latter definition.

`kpTrace_linearTensor_slice` factors a two-sided slice of a restricted tensor as a constant times a two-sided translate of the varying factor. It uses the cofinite normalization on the distinguished subgroups to split the finite product at the selected place.

`kpTraceLinearSupercusp.slices` applies this computation at a finite place, identifying the adelic inclusion by `kpTraceLinearCoordinate.single`. Vanishing of constant terms is stable under both translations and multiplication by the remaining scalar. The transport theorem `hasVanishingConstantTerms_comp_ringEquiv` then converts between the two models of the finite completion.
