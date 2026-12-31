# Testing the localized transfer by elliptic inversion on Levis

The reduction in Mœglin–Waldspurger, volume I, §§5.8–9 (pp. 137 and 139), uses elliptic inversion on a suitable Levi for a nonelliptic element. This module formulates a sufficient criterion for that argument at the real localized test quotient. The system of matching data and `Z.Fibers s O` are fixed. Both the cutoffs and the source rays use `KOrbital.locus O`.

`RayJet.flat_of_frequently` proves that a smooth extension has zero Taylor series if it agrees arbitrarily close to zero from the right with a function smaller than every power of the parameter. Indeed, the first nonzero coefficient would give a nonzero leading term, contradicting the little-o bound at points of agreement. The second function needs no smoothness.

`KDiagram.allowed` says that the twisting character is trivial on the full rational centralizer of the regular point. Otherwise `eval_zero` follows by lifting a class to a test and unfolding the weighted orbital integral. Consequently, if this character condition fails arbitrarily close to the origin along a ray, all the Taylor coefficients on that ray vanish for every test.

For rays satisfying the character condition on a positive germ, `Matching.Reduction` gives two alternatives.

* Direct inversion uses `Matching.Paths` on the original K-space.
* Levi inversion uses the matching equations and a `MatrixRay` on a proper Levi, with the extended support sets of `KLeviRows`. The normalized orbital values on the original ray must agree arbitrarily close to zero with those of the constant term along the Levi ray times a bounded scalar function. The Levi and the rays can depend on the sample.

Assume compatible supports, coverage of the extended pairs and comparison of transfer with the constant terms. For a class in the localized kernel, `Matching.flat` uses the matrix inverse directly in the first case and `Fibers.constant_flat` in the second. Multiplication by the bounded scalar preserves decay to all orders. The agreement criterion then gives flatness on the original ray.

`Matching.local_injective` assumes a finite family of finite-dimensional chamber charts, a stage with the shrinking property, cutoffs for the same filter, rays over the source support and reductions for the allowed sampled directions. A global representative of a class in the kernel has every sampled coefficient zero, hence has zero localization. The jet model yields a closed embedding, and measured geometric transfer is surjective for a finite elliptic family.

`Matching.decomposition_of_reduction` also assumes elliptic descent with presented blocks, the grading, leading term, detection and lifting hypotheses of `KImage`, and a jet filtration. Applying the measured image theorem and the induction kernel calculation then gives `MeasuredImage` and `Fibers.Decomposition`. The existence of the reduction data, including the constant term comparison on individual rays, is an input to this criterion.
