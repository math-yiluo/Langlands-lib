# Pole profiles of two-block intertwining pairings from full finite restrictions

The [intertwining-line pole profile](GeneralLinearResidualBlockSwapPairingPoleProfile.md)
controls all linear tests of the operator on the right half-plane.

`blockSwapIntertwiningLinePoleProfile_of_local_full` obtains the evaluation
profiles from the rank-one inputs used in the global normalization of
Mœglin–Waldspurger, §III.1. At each evaluation point the proof enlarges the
exceptional set to include its nonintegral places. The finite-place component
and measure hypotheses apply at all places that could enter the enlarged
set. The pointwise pole theorem uses the joint expansion on the full finite
restrictions, so this step applies to any section spherical outside the
given finite set.

The proof uses the finite-dimensional span of the ordinary intertwining
values on the right half-plane, as in Bernstein–Lapid, *On the meromorphic
continuation of Eisenstein series*, Theorem 2.3(3) and §8.2. Point evaluations
span the dual of this space. Each point evaluation is the standard integral
times an entire exponential of the target height, which preserves the lower
bounds on meromorphic orders. The same bounds pass to each finite linear
combination of the evaluations.
