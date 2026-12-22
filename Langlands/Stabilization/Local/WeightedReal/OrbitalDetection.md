# Detection of orbital integrals by smooth tests near the point

The module `Langlands.Stabilization.Local.WeightedReal.OrbitalDetection`
states `ManifoldOrbitalDetectionStatement`. On a real manifold, an orbital
integral whose character is trivial on the full centralizer is nonzero on
smooth compactly supported tests supported arbitrarily close to its point.

## Setting

- `G` is a topological group that is locally compact and second countable,
  with its Borel σ-algebra.
- `X` is a Hausdorff smooth manifold modelled on `𝓘(ℝ, E)` with `E` a
  finite dimensional real normed space. Its tests are
  `ManifoldTestFunction 𝓘(ℝ, E) X`, the smooth compactly supported complex
  functions `C_c^∞(X)`.
- `B : TwistedSpace G X` is a twisted space, with twisted conjugation
  `B.conj x q = x⁻¹ q x`.
- `p : X`, `H ≤ B.centralizer p`, and `m : OrbitMeasure dg H` is an orbit
  measure: a Haar measure on `H` and a quotient measure `m.ν` on `H\G`
  compatible with `dg`.
- `ω : G →* ℂˣ` is a character, and the orbital integral is the Library's
  `SimultaneousTransfer.orbital B p h m ω f`, the integral over `H\G` of
  `Hx ↦ ω(x) f(x⁻¹ p x)`.

## Statement

`ManifoldOrbitalDetectionStatement E B p h m ω` (the model space `E` is an
explicit argument) assumes:

1. `B.IsTopological`;
2. `ω` is continuous as a map to `ℂ`;
3. the conjugacy class of `p` is locally closed in `X`;
4. `ω` is trivial on the full centralizer `B.centralizer p`;
5. for every test `f`, the integrand `weightedOrbit B p h ω f` is
   integrable for `m.ν`.

It concludes: for every neighbourhood `U` of `p` there is a test `f` with
support in `U` and `orbital B p h m ω f ≠ 0`.

With `ev` the inclusion of tests into functions, this is the detection
hypothesis 4 of `OrbitalPairingStatement` (module
`Langlands.Stabilization.Local.WeightedReal.OrbitalPairing`) at a datum
whose orbit measure is `m`.

## Mathematical origin

It combines `OrbitalPositivityStatement` (module
`Langlands.Stabilization.Local.WeightedReal.OrbitalPositivity`) with smooth
bump functions. Positivity gives a neighbourhood `W` of `p` on which every
continuous real nonnegative function, nonzero at `p`, has orbital integral
with positive real part. A smooth bump function at `p` with support in
`U ∩ W`, viewed as a complex test, is such a function.
