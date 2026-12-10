# Mellin operators on finite compact test jets

The real and complex rank-one Mellin numerators can be formed with values in
the space of bounded complex-linear operators from finite compact test jets
to a complex Banach coefficient space with a compatible real scalar
action. The real cotangent chart uses a \(C^{N+1}\) angle curve \(B\).
The complex polar chart uses a continuous map \(B\) of the radial and
angular variables that is \(C^{N+1}\) on \((-1,1)\times\mathbb R\).
Each amplitude is the operator that evaluates a jet at the corresponding
point \(B\).

For jet order \(q>N+1\), `contDiff_compactTestJetEval` gives the \(N+1\)
derivatives in operator norm needed for the real angle numerator and the
complex radial endpoint numerator. In the complex case, the compact
angular restriction preserves this finite differentiability order on the
open radial strip. Angular integration is continuous linear on the compact
restriction space.

`compactTestJetCotangentOperator_spec` gives holomorphy on
\(\operatorname{Re}u>-(N+1)\). `compactTestJetPolarOperator_spec` gives
holomorphy on \(\operatorname{Re}(2u)>-(N+1)\). On
\(\operatorname{Re}u>0\), a real kernel related to the jet by
`HasCotangentAmplitude` is integrable. Applying the operator to that jet
gives the integral multiplied by \(\prod_{j=0}^N(u+j)\). The corresponding
complex claim applies to an almost everywhere strongly measurable kernel
related to the jet by `HasPolarAmplitude`, with denominator
\(\prod_{j=0}^N(2u+j)\). The continuous-kernel specification follows by
strong measurability of continuous functions.
Evaluation at a fixed jet is continuous linear in the operator and
commutes with the integrals in both formulas.

The construction uses the angle numerator in `RealCotangentMellin` and the
polar numerator in `ComplexPolarAmplitudeMellin`.
