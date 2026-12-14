# Orbital data for arbitrary finite places

`SimilitudeFiniteOrbitalData` groups ordinary and twisted orbital measures with normalized centralizer measures and the two regular transport laws. The ambient Haar measures are parameters. This allows the local comparison at a distinguished place to use the Haar measures supplied by the comparison maps.

The construction follows `SimilitudeNormalizedMeasures` for both groups. The finite tensor algebra version of unimodularity in `SimilitudeEtaleHaar` supplies the modular character identities on the restriction of scalars and its twisted centralizers. The centralizer Haar measure is normalized by its largest compact subgroup when available. Compatible quotient measures then exist by quotient integration. On the regular fibres the centralizer equivalences preserve the normalized measures.

With the comparison disabled, `match_prescribed` uses finiteness of both regular fibres and the transport laws for arbitrary functions. Given a rational trace representative and an adelic norm lift, `exists_match` transports regularity to the chosen finite place and applies `exists_similitudeMatchedPairWithin` with the full neighborhood. The resulting matched tests have ordinary stable sum one there for every choice of representatives.
