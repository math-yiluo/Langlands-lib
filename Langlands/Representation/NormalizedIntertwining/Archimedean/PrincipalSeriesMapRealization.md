# Distribution realization of a principal-series map

`HasPrincipalSeriesDistributionRealization` means that a specified map from the compact-finite principal series agrees on every input with a finite sum of measures and compact Lie derivatives. `hasPrincipalSeriesDistributionRealization_of_intertwines` realizes the target block in the height-weighted Banach space, applies the principal-series Banach extension property and evaluates the resulting smooth vectors at the identity after translation. This records the equality with the specified map pointwise on the group.

For the real field, `exists_realPrincipalSeriesSurjection` uses Casselman's theorem in quotient form and the equivalence between the character standard module and the principal series. The real Banach extension theorem realizes that surjection as a distribution transform, giving `realPrincipalSeriesDistributionQuotient`.
