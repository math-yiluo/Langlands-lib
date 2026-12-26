# Directional products along reduced galleries

For the archimedean reduction of AGIKMS, Theorem 1.8.1 and §§2.1–2.3, this module proves the multiplicativity of normalized integral operators when measures and multipliers are given on common root coordinates. It uses the chamber labels of `ArchimedeanRootDirections`, the quotient measures of `ArchimedeanRootMeasures` and the compatibility theorem of `ArchimedeanRatioIntegral`.

## Crossings

For a labeling of a finite root arrangement, `crossings i j` in [ArchimedeanRootSpectrum](ArchimedeanRootSpectrum.md) is the finite set of roots positive at $i$ and negative at $j$. It is empty for equal positive systems and consists of the crossed root when the second positive system is obtained by crossing one wall. If $j$ is between $i$ and $k$, the crossings from $i$ to $k$ are the disjoint union of the crossings from $i$ to $j$ and from $j$ to $k$. Indeed a direction positive at both ends stays positive at $j$. Applying the same fact to its negative handles a direction negative at both ends. `Between.crossings_prod` therefore factors a product with values in any commutative monoid.

For compact labels of a fixed parabolic pair $S$, use the arrangement of oriented restricted root directions. All multiples with the same orientation share a direction. `directionMultiplier f i j` multiplies the given factor of each crossing, evaluated at the parameter pulled back from $i$ to the common split dual of $S$. `directionMultiplier_mul` uses `ratio_parameter` to express the second multiplier at the transported parameter.

## Normalized integrals

`DirectionSystem σ` specifies bases for the root spaces of $S$, a nonzero nonnegative real scale per coordinate, a complex factor for each direction and parameter, and a family for every ordered pair of labels. These are assumed to be regular normalized families presented by `ByIntegral` for the exponential quotient measures of the bases and the indicated directional products. This hypothesis includes the continued unnormalized integrals and the meromorphic presentations of the multipliers.

`data` selects those presentations as `RatioIntegral` data and `normalization` recovers the supplied families. For labels in the same chamber, `same` proves the mass is one and the multiplier is identically one. At imaginary parameters for unitary $σ$, `translate` identifies the evaluated family with translation by the ratio of the representatives, using uniqueness of the normalized value.

For a between triple, `compatible` uses `RootBases.productChart` and the directional factorization on the entire parameter space. For irreducible unitary $σ$ all transported coefficients are admissible. At each imaginary parameter `comp` then identifies the composite of the two evaluated families with the evaluated direct family via `RatioIntegral.Compatible.comp`. The result concerns length-additive products and requires no inverse identity for a wall followed by its reverse.
