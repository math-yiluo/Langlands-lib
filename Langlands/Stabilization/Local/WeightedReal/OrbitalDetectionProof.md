# Proof of detection of orbital integrals by smooth tests near the point

The module `Langlands.Stabilization.Local.WeightedReal.OrbitalDetectionProof`
proves `ManifoldOrbitalDetectionStatement` (module
`Langlands.Stabilization.Local.WeightedReal.OrbitalDetection`) as the theorem
`manifoldOrbitalDetection E B p h m ω`. It imports the module
`Langlands.Stabilization.Local.WeightedReal.OrbitalPositivityProof`, whose
theorem `orbitalPositivity` proves `OrbitalPositivityStatement`.

## Auxiliary definition

- `bumpTest b`: for a smooth bump function `b : SmoothBumpFunction 𝓘(ℝ, E) p`
  on the manifold `X`, the complex test `x ↦ (b x : ℂ)` in
  `ManifoldTestFunction 𝓘(ℝ, E) X`. It is smooth as the composite of the
  real-linear map `Complex.ofRealCLM` with the smooth function `b`, and it
  has compact support because `b` does and `ofReal 0 = 0`.

## Proof

Fix the hypotheses of the statement and a neighbourhood `U` of `p`.

1. `X` is locally compact, by `ChartedSpace.locallyCompactSpace E X`, since
   `E` is a finite dimensional real normed space.
2. `orbitalPositivity` gives a neighbourhood `W` of `p` such that every
   continuous function `φ` with values real and nonnegative, support in
   `W`, `φ p ≠ 0`, and integrable orbital integrand has
   `0 < (orbital B p h m ω φ).re`.
3. `SmoothBumpFunction.nhds_basis_tsupport` gives a smooth bump function `b`
   at `p` whose topological support lies in `U ∩ W`. The support of
   `bumpTest b` lies in the support of `b`, hence in `U ∩ W`.
4. `bumpTest b` is continuous, real, nonnegative (`b.nonneg`) and equals
   `1` at `p` (`b.eq_one`); its orbital integrand is integrable by
   hypothesis. Step 2 gives that the real part of
   `orbital B p h m ω (bumpTest b)` is positive, so this orbital integral
   is nonzero, and `bumpTest b` is the required test with support in `U`.
