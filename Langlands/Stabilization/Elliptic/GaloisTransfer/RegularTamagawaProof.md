# The regular elliptic identity with Tamagawa measures

The proof applies `GaloisTransfer.regularTamagawaReduction` to the orbital
comparison `Elliptic.regularOrbitalData`, the coefficient formula
`GaloisTransfer.regularCoefficient` and the stabilization identity
`GaloisTransfer.regularStabilization`.

The orbital comparison uses `Ono` on the ambient centralizers to identify the
rational term with `torusTerm`. On both sides of matching, the corresponding
`Ono` hypotheses identify the normalized integrals with the ordinary ones.
This turns ordinary matching into the matching needed for stabilization.
The stabilization identity uses `GlobalTorusTateNakayamaStatement` and
`TorusShaDualityStatement` and gives the sum with the original coefficients
and stable terms.

Under `TripleSection.GroupVolumes`, the coefficient formula identifies the
two group factors with the covolumes of the chosen measures. Substitution
gives `volumeCoefficient` with its reciprocal outer automorphism factor and
`volumeStableTerm` with the endoscopic covolume multiplying the sum of
ordinary stable orbital integrals. These equalities hold for each
representative. Ordinary matching then gives the identity for the sum of
their products.
