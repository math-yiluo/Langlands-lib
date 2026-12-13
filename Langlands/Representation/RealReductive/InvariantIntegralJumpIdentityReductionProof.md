# Reduction of the invariant integral jump identity

`Langlands.RealReductive.invariantIntegralJumpIdentityReduction` proves
`InvariantIntegralJumpIdentityReductionStatement`. The conclusion is the
jump identity for the given Cayley transform, conditional on simultaneous
semiregular descent, the rank-one profile formula, regularity of the
invariant integral, and compact approximation in the Schwartz seminorms.

## Local calculation

Fix the Cartans, plane, points of the two covers and compatible measures.
Take the nonzero constant `c` from `SemiregularOrbitalDescentStatement`
before choosing the Schwartz function or word. Put `a(Y) = Im α(Y)`.
For each compactly supported test, descent supplies a common family of
rank-one tests on both regular sides. On the split side the chosen smooth
extension agrees with the invariant integral at all these regular points.

`InvariantIntegralJumpCompact` applies `RankOneOrbitalProfileStatement`
and the calculus of `InvariantIntegralJumpProfiles` to this family. For
every word it gives both limits and computes the positive limit minus the
negative limit as `c` times the transformed word on the split extension.
The same `c` works throughout. This is the derivative relation of Bouaziz,
*Intégrales orbitales sur les groupes de Lie réductifs* (1994), §3.2,
printed pp. 579–580, especially I3. See also Knapp, *Representation Theory
of Semisimple Groups* (1986), §XI.3, (11.36), printed p. 398, and §XI.4,
item (3), printed pp. 402–403.

## Passage to Schwartz functions

Choose compactly supported approximants `gᵢ` by
`SchwartzCompactApproximationStatement`. For the density argument in the
literature see Harish-Chandra, *Discrete series for semisimple Lie groups
II* (1966), Theorem 2, printed p. 20 and §13, printed pp. 26–27. The proof
uses the following consequences of `InvariantIntegralRegularityStatement`
on each Cartan.

1. Choose smooth extensions for the approximants. For `f` use the given
   extension on the split side and choose one on the original side.
   Subtraction of extensions gives an extension for `f − gᵢ`. Indeed
   the orbit integrands subtract pointwise on the quotient and are
   integrable at regular points, so the integrals subtract as well.
2. For each ordinary word `approxBound` applies the estimate of weight
   zero to this difference. The resulting bound is uniform over the
   imaginary-regular locus. It tends to zero as a finite sum of mixed
   seminorms multiplied by a finite constant. The argument works in
   `ℝ≥0∞` even when an individual seminorm is infinite.
3. On the original Cartan `regularApprox` transfers the bound to the
   invariant integrals themselves by locality on the open regular locus.
   Descent for `g₀` shows that the punctured line is regular near zero.
   For each index take the limit in the distance inequality on each
   side using `tendstoLimits`. This gives convergence to the two limits
   assumed for `f`.
4. At `x'` the bound gives convergence for every ordinary word on the
   split extensions. `tendstoTwist` in `InvariantIntegralJumpDerivative`
   gives convergence for the transformed word by induction.

The differences of the two limits for `gᵢ` therefore converge both to
the prescribed difference for `f` and to `c` times its transformed value.
Uniqueness of the limit proves the assertion.
