# Weighted integration on rectangles of finite products

`WeightedProductIntegralStatement` gives the change of variables for a finite product when each coordinate is restricted to a set, given a measurable nonnegative density, and then mapped by a measurable function. Against the resulting product measure, integrating a strongly measurable function equals integrating its pullback against the product of the coordinate densities on the original rectangle. The two integrability conditions are equivalent. The original and pushed-forward coordinate measures are assumed sigma-finite.

The proof reindexes the Tonelli formula for products of separate functions from `Fin n` to the coordinate index type. It compares measures on measurable rectangles to identify the joint density. Restriction to a rectangle and coordinatewise pushforward both commute with the finite product. The change of measure and the pushforward formula then give the Bochner integral identity, and their integrability counterparts give the equivalence.

This follows from the rectangle characterization of finite product measures. In particular it applies when some coordinates are inverted on a tail while the others are restricted to a bounded piece and left in the original coordinates.
