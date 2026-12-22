# Smooth regularity on curves of unnormalized Weyl operators

This module links the unnormalized continuation in `ArchimedeanWeylSmooth`
to the specialization argument for AGIKMS, arXiv:2410.13504v3, Appendix
A.6 p. 151. For a curve of smooth intertwiners, `Wall.CurveRegularity`
requires meromorphic Hilbert tests for all smooth inputs, simultaneous
continuity of these tests on a punctured neighbourhood of every point,
and `Wall.Poles` at each point. The last property gives a smooth
vector-valued numerator in a fixed compact picture for each smooth input.

`WeylLift.Continuation.curveRegularity` proves these properties for a
unitary inducing representation, a continuation of its unnormalized
integral and an admissible curve \(p\). Admissibility means that the curve
is holomorphic and no denominator vanishes identically on the curve.
The meromorphic exhaustion gives scalar meromorphy and puts the image
of a punctured neighbourhood in the common open domain. On that domain
regularity of the Hilbert tests gives differentiability, hence continuity.

For `Continuation.poles`, choose one shifted region containing \(p(a)\).
On its open preimage take the fixed-picture evaluation of the corresponding
numerator on a flat input. `regular_smooth` gives holomorphy against each
continuous functional in the smooth topology. The denominator is analytic
and nonzero on a punctured neighbourhood. The clearing identity for
operators expresses this numerator there as the scalar denominator times
the fixed-picture evaluation of the continuation. Factoring out the order
of vanishing via `HasPoleBound.of_denominator` gives the required bound.

`CurveRegularity.specialize` uses regularity in both directions and an
initial reflected pairing to propagate adjointness. Given the unnormalized
Plancherel comparison, unitarity of the inducing representations and
continuity of the parameter curves at an imaginary point, it yields the
regular smooth Arthur values there, inverse to one another, and both
inverse identities on a neighbourhood with the central values filled in.
