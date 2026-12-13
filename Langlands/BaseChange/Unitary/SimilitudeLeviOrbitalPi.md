# Orbital measures for a finite product

`OrbitalMeasuresAt` packages a two-sided Haar measure on a twisted centralizer together with a quotient measure compatible with the specified ambient measure. `ofFamily` selects these measures from `RegularOrbitalMeasures` at a point of its domain.

For a finite family of second countable locally compact Hausdorff groups with two-sided ambient Haar measures and continuous twists, `OrbitalMeasuresAt.exists_pi` constructs such data on the product with the coordinatewise twist. The centralizer measure pushed into the product group equals the product of the pushed-forward factor measures. For continuous factor functions with integrable orbit functions, the tensor has integrable orbit function and its orbital integral factors.

The construction follows the product normalization used in `LeviTwistedTemperedOrbitalDensity`. The coordinate formula for the twist identifies the centralizer with the product of factor centralizers. Transport product Haar through this equivalence, verify its normalization by `Measure.pi_map_pi` and choose a compatible quotient by `compatibleMeasureExists`. The tensor assertion is then `piTwistedOrbitalIntegral`.
