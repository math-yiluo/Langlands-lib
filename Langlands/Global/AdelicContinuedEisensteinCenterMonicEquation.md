# The central equation on the holomorphy domain of the Eisenstein series

`continuedEisensteinCenterMonicEquation` proves `ContinuedEisensteinCenterMonicEquationStatement`. Assume Fréchet-valued meromorphic continuation, and let `E` be a pointwise continuation of the Eisenstein series of a square-integrable inducing form. The equation from `regularEisensteinCenterMonicEquation` holds on every smooth infinite slice of `E(λ)` for every `λ` in its pointwise holomorphy domain. The degree and coefficients in the actual ambient enveloping centre are independent of the choice of continuation.

For a smooth split-central Levi ray with logarithmic direction `C`, the scalar in the equation is `κ(λ) = ⟨ρ_P + λ, C⟩`. The operator of degree `n` is `κ(λ)^n · 1 + ∑ᵢ κ(λ)^i · zᵢ`. The result includes degree zero and gives smoothness throughout the same domain.

## Proof

- `smoothSliceDifferentialValue` applies a genuine enveloping operator on an infinite slice and evaluates at the chosen archimedean point. In a uniform-growth space this equals `UniformGrowthFrechetSpace.differentialEvaluation` at the corresponding adelic point, by the equivariance of the finite slice map.
- `eisensteinSmoothSliceDifferentialMeromorphic` uses a local weakly holomorphic growth lift to show that this differential evaluation is holomorphic wherever the original family is pointwise holomorphic. At an arbitrary parameter the local Fréchet-valued meromorphic family supplies a scalar denominator and numerator via the same continuous linear evaluation. Continuity extends the denominator identity to the entire intersection of the denominator neighbourhood and the pointwise holomorphy domain.
- The coefficients `κ(λ)^i` are entire in linear coordinates. Evaluating the monic equation at a fixed point in a fixed slice gives a finite sum of scalar meromorphic functions with the same holomorphy domain. It vanishes in a common regular chamber by the equation for the actual rational sum. `ParabolicRootPresentation.eqOn_of_regularParameter` extends the identity to the given domain. Extensionality over the infinite slice gives the operator equation. Smoothness follows from `eisensteinHolomorphyAutomorphy`.

The local meromorphic argument uses the Fréchet-valued continuation of Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series*, §§3.1 and 8.6. The central equation is used for the spectral separation in Delorme, *On the spectral theorem of Langlands*, §4.2, proof of (4.6).
