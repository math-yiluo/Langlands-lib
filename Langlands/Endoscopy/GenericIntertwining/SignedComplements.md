# Maximal moves from integrals on complementary subgroups

In [AGIKMS v3](https://arxiv.org/abs/2410.13504v3), §2.3, p. 41,
the root space decomposition gives rise to a product of unnormalized
operators. `LiftProduct.Split.calibrated_of_complements` gives a
nonarchimedean sufficient criterion for this step. It uses the integral
of §1.7, pp. 23–24, and keeps the choice of root measures in §1.2,
p. 17, explicit.

For each of the three lifts, `RootBoxes.Complement` specifies a closed
complement to the quotient kernel, a Haar measure on the complement and
a surjective parametrization carrying the indicated product measure to
it. At the chosen level, a radical element can be factored with its
complementary part at that level, and the parameter preimage of the
level is a product of boxes. Uniqueness of the complementary part gives
`mem_patch`. The first complement lies in the overlap, so the image of
its level in the first quotient is precisely the patch used for the
comparison. Here the first level is conjugated back by the second lift.

The proof uses the three chamber identifications of `RootRadicals`,
the ordered splitting of the initial radical and disjointness of final
opposites. A maximal move enlarges the inversion set, giving kernel
inclusion. The first complement is supported on the old negative
directions, hence lies in the overlap. With compact containment in
each radical, the complement integral gives the quotient integral and
its Haar measure induces an invariant quotient measure. The computation
in `SignedVolumes` now gives `Calibrated`. Its `eq_comp` theorem includes
the correction for the three representatives.

This argument requires a closed initial Levi, smooth inducing action and
the three actual weak integral formulas on the respective subgroups.
The hypotheses on the root groups, coordinates, measures and convergent
operators must still be checked in each realization.
