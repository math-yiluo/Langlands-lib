# Proof of the comparison modulo proper induction

`twistedInducedTraces` proves
[TwistedInducedTracesStatement](TwistedInducedTraces.md).
An isomorphism has full image since the identity factors through it.
Conversely, the composite Levi inclusion is a closed subgroup and
therefore a monomorphism on underlying objects. With full image,
`DynamicContainment.isIso_of_range_eq_top` gives an underlying
isomorphism, which `TorusIsomorphismLocus.isIso_of_underlying` lifts
to the group schemes.

On each compact representative the descent row and the simultaneous
transfer constant term are represented by the same normalized integral.
Surjectivity onto the compact quotient therefore identifies the linear
maps. These two comparisons match the generators of the induced
subspaces, using descent coverage to obtain a row for each proper Levi.

If \(q\) is cuspidal, the normalized constant term of a compact
component vanishes by separation on common regular points. At these
points the evaluation is the orbital value of \(q\) multiplied by the
height indicator. Induction on the span then gives annihilation by all
induced forms. Conversely, pull back a regular evaluation and take the
component at the height of the ambient point, where the indicator is
one.

The representation reduction writes each trace as a scalar multiple
of a representative trace plus an induced form. This gives the span
identity by the two inclusions. On cuspidal classes the induced part
vanishes at every height. Taking the scalar outside the Fourier sum
gives the assertion on the imaginary torus.
Here the same representative and phase work for every cuspidal class
because the reduction chooses them before evaluating any compact
component. Only the trace congruence in `EpsilonBound.Reduction` is
needed for this comparison. The equality of series uses `tsum_mul_left`
and asserts no convergence or uniform bound.
