# Ambient classes with prescribed multipliers

The product comparison of Clozel (1990), §6.1, pp. 282–285 uses ambient
representatives lying in the multiplier chart. The product construction
`ChartOrbitalFamily.product` retains the explicit tuple of representatives
and the measures of `SimilitudeStableProducts`. Thus membership conditions
on individual representatives pass directly to each coordinate. The stable
sum of a pure tensor is still the product of the local stable sums.

For the twisted side, suppose a multiplier $b$ in the image has norm equal
to the multiplier of the regular base point. For every norm representative
$δ$, the ratio $b/ν(δ)$ is a multiplier of norm one. Hilbert 90 for the
multiplier image writes this ratio as $σ(a)/a$. Twisted conjugation by a
point of multiplier $a$ therefore gives a representative of multiplier
$b$. The measures are already specified on the whole fibre, so moving
representatives preserves their transport properties.

`productTransport` assembles centralizer isomorphisms coordinatewise.
When each local centralizer measure is transported from the corresponding
reference measure, the product isomorphism preserves the measures. This
follows by mapping both measures into the product group, commuting product
and pushforward, and using the closed embedding of the centralizer.
