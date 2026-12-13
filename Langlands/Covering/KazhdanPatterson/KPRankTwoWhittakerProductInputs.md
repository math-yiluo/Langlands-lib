# Local data for the rank-two Whittaker product

These lemmas prepare the local hypotheses of the Eisenstein Whittaker product formula for the test sections in Kazhdan–Patterson, *Metaplectic forms*, §II.3, pp. 130–131.

* At a finite place outside the exceptional set, `KPRankTwoGaussExpansion.conductor_iff` identifies the annihilator of the integer ring with the ring itself. Self-duality makes the square of its volume one. Comparing the volume with one in the extended nonnegative reals gives equality.
* A complex flat family with nonzero Jacquet value at one parameter has nonzero sections at every parameter. A zero section forces the original section to vanish on the unitary group by flatness, hence everywhere by uniqueness of extension. Its integral would then vanish.
* The unipotent lifts agree by `UnipotentLiftFamily.lift_eq`, since the projection kernel is central and killed by the covering degree.
* `kpRankTwoWhittakerProductFactors` retains the finite test functions and takes genuine extensions of the complex sections. Nonvanishing follows from the prescribed Weyl or identity values at finite places and restriction to the splitting at complex places. Right level invariance and normalization give value one on lifted levels outside any set containing the exceptional and infinite places.
* The complex lift of the long Weyl element projects to the corresponding permutation matrix over the completion. The complex place isomorphism preserves all its zero and one entries.
