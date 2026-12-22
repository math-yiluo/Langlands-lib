# Adjointness by reflection in the imaginary axis

This internal continuation argument isolates the initial integral calculation
needed for unitarity in AGIKMS, arXiv:2410.13504v3, Appendix A.6 p. 151.
For two opposite unnormalized families \(A,B\), `ReflectedPairing` at \(z\)
means that in every fixed pair of compact pictures,
\[
  \langle A(z)F,D\rangle = \langle F,B(-\bar z)D\rangle
\]
for all smooth inputs \(F,D\). The inner product is linear in the second
variable. `MeromorphicTests` requires meromorphy everywhere of all scalar
Hilbert tests on fixed smooth inputs. `ContinuousTestsAt` requires continuity
of all these tests at the specified point.

Conjugating a complex derivative on both sides gives a derivative of the
conjugated function at the conjugate point. Applying this near a point after
clearing a pole by a power, and composing with negation, shows that
\(g\mapsto (z\mapsto\overline{g(-\bar z)})\) preserves meromorphy with
reflected base point. The difference of two meromorphic functions agreeing
on a punctured neighbourhood has infinite order there and hence everywhere
on the connected plane. Taking limits gives equality at points where both
functions are continuous.

`ReflectedPairing.propagate` applies this argument to the scalar tests
\(\langle D,A(z)F\rangle\) and the reflection of \(\langle F,B(z)D\rangle\).
It assumes the initial reflected pairing on a punctured neighbourhood.
`adjointAlong_of_reflected` assumes a common punctured neighbourhood of
an imaginary point on which all scalar tests of both families are continuous.
On the vertical approach reflection fixes the parameter. Choosing the
current pictures removes the flat transports and yields `AdjointAlong`.
The initial pairing and the analytic hypotheses are separate inputs.
