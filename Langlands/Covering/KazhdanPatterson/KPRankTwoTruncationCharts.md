# Compatible measure and coordinate choices for truncation

The standard truncation estimate uses data at every standard Levi. `LeviChart` bundles an Iwasawa-compatible Haar measure, real parameter coordinates and a continuous compactly supported weight with integral one. `extend_leviChart` extends any prescribed chart at one index while keeping it exactly. This permits the use of the measure and chart of an inducing Hilbert basis in the asymptotic formula.

The constructions follow the standard normalizations in `LocalWavePacketStandardLimitProof`. Apply `leviProjectionExistence` to each standard presentation for the projections. Choose the measures by `wavePacketIwasawaCompatibleMeasureExistence`, the coordinate maps by finite dimensionality and the weights by `BoundedWavePacket.exists_weight`. Update the resulting dependent function at the prescribed index.

`CentreChart` records a basis of the relative central directions and a section realizing their logarithms. The same norm-one Haar measure gives the disintegration on the adelic group and the measure-preserving coordinates on its rational quotient. `exists_centreChart` takes the basis from finite dimensionality and applies `wavePacketCentreCoordinates`, computing the logarithms by factoring the positive central points through the maximal split torus.
