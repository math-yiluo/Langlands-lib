# Contracting tests in the common discrete family

This application of the regular place method of Flicker and Kazhdan, *Metaplectic correspondence* (1986), §§19–20 and 28, separates the local power traces from the global comparison of their products. The family `IsNearSpectrum` spans the prescribed central sector with the two auxiliary elliptic conditions and almost everywhere lifting. `IsNearModel` uses a fixed-centre target at `none` and actual local models at the other indices.

## Local input

`HasKPBoundedRay` expresses a family of positive power traces by multisets of complex units. Their lengths are uniformly bounded, the source length is positive and every matching index has this same length.

`KPTraceCoverData.eventually_nearRay` gives such a family at almost every finite place. In any open subgroup choose a compact open Iwahori contraction for the covered power of the diagonal with uniformizer exponents $(r',r'-1,\ldots,0)$ in rank $r'+1$. For the tests `kpContractingTest` at this level, `exists_kpCoverRay` gives the power sums simultaneously for the source and all the covered constituents. The nonzero Borel quotient at the source follows from `eventually_nearSource_borel`. Equivalence to the source at a matching place follows from `globalLift_iff_target_equiv` in the prescribed sector, giving equality of the lengths there.

## Global implication

`HasNearRayComparison` asks, for each finite set of free places disjoint from the two auxiliary places, for infinitely many choices of the extra place where all sufficiently small compact open contraction levels give the following comparisons. A selection containing the source and matching both auxiliary types must satisfy the product identity with the contracting tests. For any missed member matching away from the free, auxiliary and extra places, some selection containing that member and excluding the source must satisfy the identity as well. The lower bound on the power may depend on the free tests.

`globalLift_of_nearRay` assumes these comparisons for the given family and local models in rank at least two. It chooses an extra place outside the free and auxiliary sets where the local conclusion also holds, then a common level inside the required subgroup. `HasKPRayTailComparison.regular` converts all the selections to regular comparisons using the first coordinate character with the same power sums for every selection. The moving-place argument in `globalLift_of_nearSpectrum` now gives existence of an everywhere lift in the sector and equality with every almost everywhere lift there satisfying the two auxiliary conditions. The product comparisons themselves are hypotheses.
