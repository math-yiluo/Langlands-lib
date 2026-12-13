# Support of the finite Whittaker residue

`IsKPRankTwoWhittakerAnalyticResidue.exists_support` proves the support bound in Theorem II.3.1(a) of Kazhdan and Patterson, *Metaplectic forms*, given an analytic residue for the specified local data. The local vanishing theorem gives positive constants equal to one away from the distinguished finite places. If the root norm exceeds the corresponding bound at any place, every summand has a zero Jacquet factor there for every parameter, by right invariance of the test family. The finite expression and hence its continuation on the defining right half-plane vanish.

The meromorphic continuation has infinite order at a point of that half-plane. The identity principle for meromorphic order on the complex plane gives infinite order at zero, hence vanishing on a punctured neighbourhood. Uniqueness of the normalized limit gives zero residue, with no restriction on the assigned value of the continuation at zero.

`hasKPRankTwoWhittakerResidueProperties_of_eq_mul` combines such a support bound with the transformation law of part (b) for a function which agrees with the residue up to a common scalar on finite arguments. The scalar commutes with the Weyl character and half modulus. Both character values are units, so the product cancels against its inverse, yielding the prescribed normalization.
