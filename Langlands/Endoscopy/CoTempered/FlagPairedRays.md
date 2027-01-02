# Paired rays for two rational integrals

For the upper comparison of AGIKMS, Theorem 6.5.1, compact adjunction uses two unnormalized intertwining integrals at reflected twists. This is an internal application of the rational convergence theorem in `BlockOrders.rationalRegionAlong` and the reflection criterion in `FlagReflectedCone`.

`FlagCompact.CommonForm` asks for rational presentations of the two point parabolics on a fixed embedded Levi and split component. They must give the indicated radical subgroups and induce the same Weyl form. The presentations can have different defining cocharacters.

`FlagCompact.pairedRays` assumes an admissible finite-length inducing representation, the valuation map of the chosen rational characters, and the full axes with nonzero diagonal degrees. The compact subgroup supplies the Iwasawa decompositions. With positive orbit masses in both orders the result gives a mixed direction \(x\) and a meromorphic family in each order. The first family realizes its integral on an open set containing all sufficiently late \(nx\), and the second on an open set containing all sufficiently late \(-\overline{nx}\).

For one direction, `admitsRay` uses the zero shift in `Valuations.onLevi_ray` and applies full rational convergence along the strict ray. `rayEntry` identifies the original order map by `IsOrderMap.eq`, uses the given point subgroup identifications, and applies `Series.entryAlong` with the assigned mass. For the two directions, `FlagCone.exists_strict` gives \(x\), `FlagCone.reflected` gives strictness in reverse order, and reflection commutes with multiplication by a natural number. This yields the two entries without any assertion of absolute convergence for the two integrals at the same argument.
