# Nonstandard comparison from open loci with prescribed cameral jets

This is a conditional application of the choice of global sections in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.6.6, to the comparison in §8.8.7. The goal is the local nonstandard assertion of §1.12.7. The construction uses the two stable fibres at a common finite point.

## From a parameter to a finite point

`parameterBase Z E` extends the comparison base to `E`. For a given map from the spectrum of a trace pair's field to `Z`, `TracePair.IsParameterFiber` asks for a rational point of the extended base projecting to that map, two complexes satisfying `CameralChartData.HasPointwiseData` there, and the two stable fibre identifications at the resulting finite point. For a parameter on the principal open chosen by `OpenParameter.slice`, `TracePair.slice_of_parameter` compares both projections of the two rational points. Uniqueness in the pullback and `OpenParameter.point_parameter` identify the finite points, so the same complexes witness `IsSliceFiber`.

`HasJetFibers` imposes this geometric requirement on the image of an allowed vector whenever its geometric sections have the prescribed jets under every embedding of the finite parameter field into the algebraic closure. A field isomorphism with the trace field is allowed. The map from its spectrum to `Z` is specified by composing with that isomorphism on spectra.

## Choice of degree and section

`HasJetModels` fixes the curve, the two cameral data, both defect bounds and the number and length of jets. For arbitrarily high square twists it asks for compatible coordinates on the first twisted base and a tuple over the ground field. Given surjectivity of restriction, one must supply a comparison map on an ambient open, one geometric solution in that open, and `HasJetFibers`.

`HasJetModels.sliceModels` takes the maximum of the requested cutoff and the nonnegative part of the uniform interpolation threshold. For that twist, `CameralChartData.jetThreshold` proves the required surjectivity. Pulling the open back along the affine parametrization of the fibre gives a nonempty open by `CameralJetCoordinates.meets` and `LinearJetFiber.onOpen`. Choose its geometrically integral principal open once. For any parameter over a finite extension, `onOpen_vector` recovers the vector and the linear restriction equation. `jet_sectionOver` gives the jet equalities, so `HasJetFibers` applies. Functoriality of `Spec.map` identifies the change of field with composition of the algebra maps. Applying `slice_of_parameter` proves `HasSliceModels`.

## Local consequence and remaining hypotheses

`LocalPair.HasJetProducts` retains the integral Picard models, fixed scalar conditions and neutral kernels of `HasSliceProducts`, replacing its slice hypothesis by `HasJetModels`. The theorem `nonstandard_of_jet_products` applies `nonstandard_of_slice_products` after this construction. Its ten support hypotheses remain explicit. The construction assumes the geometric solution in the open, the compatible coordinates, the Picard data and the required paired realizations. It does not deduce transversality, anisotropy or the existence of stable fibre identifications from interpolation alone.
