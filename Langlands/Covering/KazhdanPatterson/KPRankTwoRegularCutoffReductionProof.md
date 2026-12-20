# Removing regular cutoffs and recovering the character factors

`kpRankTwoRegularCutoffReduction` proves `KPRankTwoRegularCutoffReductionStatement`. It uses residual Speh Hecke data, the metaplectic correspondence statement and the regular cutoff criterion as hypotheses.

## From cutoffs to regular matching

`kpRankTwoRegularMatching_of_regularCutoff` works under the local residual hypothesis. Take the volume ratio supplied by `kpOrdinaryRestrictedProduct`. Keep the labels, Harish-Chandra equations and finite completion identifications from the cutoff criterion. Apply `kpRankTwoFiniteTransfer` to select projected Haar ratios and one matching ordinary finite tuple for each anti-genuine tuple. Rescale its components by `kpMatchedTraceScale`. The product formula and `kpFiniteTestProduct_smul` make this rescaling exactly multiplication by `kpOrbitalWordScale`.

On the ordinary side compose the label projection, the infinite operator for the scaled kernel and the rescaled finite product operator, in that order. The restricted product formula cancels the volume ratio and identifies this composite with the operator used in the cutoff identity. The label projection preserves trace class on the discrete spectrum. Commutation outside the selected places gives the required outside fixedness. Apply the two cutoff trace convergence results word by word and Fourier decay for `KPLineExpansion`. The cutoff comparison then expresses the difference of the limiting word traces as the difference of two line traces.

## From a positive weight to one factorization

Fix an outside-spherical ordinary summand with a weight of positive real part. The label projection formula forces a nonzero unprojected weight. Use the restricted product formula and `kpOrdinaryComponentDetection` to factor it into the trace of an occurring infinite representation and a product of local distribution characters. Nonvanishing gives a nonzero infinite trace and nonzero character values on the unscaled matched finite functions.

Map the regular graph from `kpArchRegularGraph` by $(b,g)\mapsto(b,αg)$ using the common scale from the cutoff hypothesis. The absolute character equality on this image and the nonzero trace allow `kpArchMatchedCharacter` to supply one unit phase for all regular pairs and the projected square trace factor. At each selected finite place `kpRankTwoSignedLocalLift` gives a signed lift on all matches. The transfer identities on the rescaled tests turn the product into genuine characters times the product of the signs. Combining these signs with the archimedean phase and restoring the label projection gives exactly the asserted weights.

## Discrete trace comparison

Use `kpRankTwoLocalResidual_of_speh` for the local residual hypothesis. Apply `kpRankTwoRegularMatchingReduction` to obtain the discrete moment identity, then `kpRankTwoDiscreteMomentReduction` with `kpDiscreteFiniteComponent` to conclude the discrete trace comparison under the stated inputs.
