# Pole profiles of two-block intertwining pairings

`HasBlockSwapIntertwiningLinePoleProfile` asserts that any scalar function
represented on \(\sigma < \operatorname{Re} z\) by a complex-linear functional
of the two-block intertwining values has a meromorphic continuation with the
specified pole profile. In the cuspidal-pair application the only possible
pole in \(\operatorname{Re} z\geq 0\) is at \(1\), where it has order at most
one and requires a contragredient pair.

The proof uses the finite-dimensional span of the ordinary intertwining
values on the right half-plane, as in Bernstein–Lapid, *On the meromorphic
continuation of Eisenstein series*, Theorem 2.3(3) and §8.2. Point evaluations
span the dual of this space. Each point evaluation is the standard integral
times an entire exponential of the target height, which preserves the lower
bounds on meromorphic orders. The same bounds pass to each finite linear
combination of the evaluations.

An integral against a fixed weight defines a linear functional on the span
when its integrands on the generators are absolutely integrable. The proof
extends integrability by linearity and applies the pole profile to this
functional. `HasBlockSwapIntertwiningLinePoleProfile.inducingLeviPairingAt`
specializes the integral to the norm-one Levi quotient pairing at a fixed
point, with the conjugated inducing test as the weight and absolute
integrability as an explicit hypothesis. Such pairings occur in the packet
inner product of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §II.2.

`blockSwapIntertwiningLinePoleProfile_of_local` obtains the evaluation
profiles from the rank-one inputs used in the global normalization of
Mœglin–Waldspurger, §III.1. At each evaluation point the proof enlarges the
exceptional set to include its nonintegral places. The finite-place component
and measure hypotheses apply at all places that could enter the enlarged
set.
