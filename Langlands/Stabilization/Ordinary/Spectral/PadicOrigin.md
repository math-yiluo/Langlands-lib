# Ordinary specialization of the p-adic weighted trace

For the weighted characters in Arthur, *A stable trace formula I*, §6,
p. 88, we need the ordinary normalization of the local induced action.
This calculation uses Waldspurger, *La formule des traces locale tordue*,
arXiv:1205.1100v2, §2.5(3), p. 37, §2.7, p. 39, and §6.4, pp. 133–134.
It works in the normalized section space of `WeightedPadic.TwistedInduction`
for the base parabolic of `RationalChambers`.

`PadicOrigin` takes the two twists to be identities, the Levi origin to
be the ambient identity, the ambient twisting character to be trivial,
and the inducing intertwiner to be the identity. The inducing object is
an existing `TemperedOmega`. No irreducibility is required.

* `right` and `base_one` identify the right action at the identity and
  the image of the Levi origin in the base chart. Hence the action on
  the unipotent radical at this point is the identity. Its pushforward
  preserves Haar measure. `root_one` uses `ParabolicChart.scale_unique`
  on that closed subgroup to identify the square of the modulus factor,
  and nonnegativity to recover the factor itself.
* `origin_one` uses the inducing transformation law with both displacement
  and Levi element equal to the identity. The height at the identity
  vanishes, so the imaginary twist contributes one. The resulting pointwise
  identity of sections implies equality of operators by injectivity of
  the compact picture equivalence.
* `trace_eq` removes the origin in the twisted distribution. The integrated
  action \(U_s(f)\) has finite rank by admissibility. Cyclicity with that
  finite-rank factor gives \(\operatorname{tr}(W_s U_s(f))\) even on an
  infinite-dimensional space.

`ordinaryCoefficient` integrates the last trace against the negative
height phase \(\operatorname{phase}(-e(y),s)\). For the probability Haar
measure this is the normalized Fourier coefficient. `ordinary_family`
extracts one compact picture and weight from `IsWeightedFamily` for the
chosen inducing object. Pointwise equality gives the same coefficient as
`rationalCoefficient` for all tests, heights and measures, using Lean's
Bochner integral convention. This step requires a supplied weighted
family. It proves neither its existence nor integrability of the traces.
