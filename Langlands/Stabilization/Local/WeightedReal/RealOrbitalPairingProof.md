# Proof of the pairing of real weighted orbital integrals

The module `Langlands.Stabilization.Local.WeightedReal.RealOrbitalPairingProof`
proves `RealOrbitalPairingStatement` (module
`Langlands.Stabilization.Local.WeightedReal.RealOrbitalPairing`) as the
theorem `realOrbitalPairing`. It applies the general pairing theorem
`orbitalPairing` (module `OrbitalPairingProof`, proving
`OrbitalPairingStatement`) to the twisted space `M̃(ℝ) = rationalTwist τ`,
the neutral centralizers `X.neutral`, the character `ω_M = leviCharacter D w`,
the smooth compactly supported tests on `M(ℝ)` and the family of linear forms
`realJForm` below.

## The linear forms on `C_c^∞(G(ℝ)) ⊗ Mes(G(ℝ))`

Fix the reference Haar measure `dg₀ = Measure.haar` on `G(ℝ)`. For a point
`p` and a Haar measure `dh` on `X.neutral p`, `realJForm X w hL p dh` is the
composite of the coordinate isomorphism
`HaarLine.testCoord : C_c^∞(G(ℝ)) ⊗ Mes(G(ℝ)) ≃ C_c^∞(G(ℝ))` of `dg₀`
(`f ⊗ x ↦ coord_{dg₀}(x) • f`) with the linear map `f ↦ weightedJ X w p dg₀ dh f`.
That map is linear by the first law of `ElementLaws`.

- `realJForm_tmul`: the value at `f ⊗ dg` is `weightedJ X w p dg dh f`.
  Indeed `coord_{dg₀}(dg) = c(dg, dg₀)` (`HaarLine.coord_vec`), linearity
  moves it out, and the Haar law of `ElementLaws` with `dh' = dh` gives
  `weightedJ X w p dg dh f = c(dg, dg₀) / c(dh, dh) · weightedJ X w p dg₀ dh f`
  with `c(dh, dh) = 1`.
- `realJForm_haar`: `realJForm p dh' = c(dh', dh)⁻¹ • realJForm p dh`, from
  the Haar law with `dg' = dg = dg₀`.
- `realJForm_conj`: under conjugation by `y`, with `e` the conjugation
  isomorphism of neutral centralizers and `dh'` the transport of `dh`, the
  form is multiplied by `ω_M(y)⁻¹`, from the conjugation law.
- `realJForm_eq_zero`: the form vanishes when `ω_M` is nontrivial on the full
  centralizer, from the vanishing law.

These are the three hypotheses on `J` in `OrbitalPairingStatement`.

## The hypotheses on the orbital side

- `realRationalTwist_isTopological`: `rationalTwist τ` is a topological
  twisted space (`TwistedSpace.ofAut_isTopological`), because the point map
  of `τ` and of its inverse are continuous (`continuous_rationalPointMap`).
- Local closedness of classes and equivariance of the neutral centralizers
  are hypotheses of the statement, passed on unchanged.
- `realDetection`: when `ω_M` is trivial on the full centralizer, every
  neighbourhood of the point supports a test with nonzero orbital integral.
  This is `manifoldOrbitalDetection` (module `OrbitalDetectionProof`,
  proving `ManifoldOrbitalDetectionStatement`) for the manifold `M(ℝ)`. The
  continuity of `ω_M` is that of `ω` composed with the continuous point map
  of `D.j` (`continuous_rationalPoints_map`). `realDetection` takes as a
  premise the integrability of the weighted orbit function of every smooth
  compactly supported test on `M(ℝ)`; `realOrbitalPairing` supplies it from
  the statement's hypothesis `hint` at the datum `t`. The orbital form
  evaluated at a test is by definition the orbital integral `orbital`.
- Vanishing of the orbital forms when `ω_M` is nontrivial on the full
  centralizer: `orbitalCancellation` (module `OrbitalCancellationProof`,
  proving `OrbitalCancellationStatement`), whose two inputs are the finite
  index hypothesis and normality. `neutral_normal` proves normality of
  `X.neutral p` in the full centralizer from the equivariance hypothesis: for
  `g` in the centralizer, `g⁻¹` fixes `p`, so the isomorphism
  `X.neutral p ≃ X.neutral (g p τ(g)⁻¹) = X.neutral p` given by the
  hypothesis at `g⁻¹` sends `n` to `g n g⁻¹`, which therefore lies in
  `X.neutral p`.

## Existence and uniqueness

`orbitalPairing` gives a unique `Φ` with
`Φ (O_t ⊗ dm*) = realJForm t.point t.orbit.dh` for every orbital datum `t`.
Evaluating at `f ⊗ dg` and using `realJForm_tmul` gives the value required
by the statement. Conversely, if `Ψ` has the required values at all
`f ⊗ dg`, then `Ψ (O_t ⊗ dm*)` and `realJForm t.point t.orbit.dh` agree on
pure tensors `f ⊗ x`, since `x = coord_{dg₀}(x) • dg₀`
(`HaarLine.coord_smul_vec_self`). By `TensorProduct.ext'` they are equal, so
`Ψ = Φ` by the uniqueness part of `orbitalPairing`.

The module uses two local instances on real points. For an affine group
scheme `H` over `ℝ`, the local instance `realPointsT2` gives that `H(ℝ)` is
Hausdorff (`rationalPoint_t2Space`). When `H` is moreover locally of finite
type over `ℝ`, the local instance `realPointsLocallyCompact`, declared in
`RealOrbitalPairing`, gives that `H(ℝ)` is locally compact; without the
finiteness condition this can fail, as for the additive group
`Spec ℝ[x₀, x₁, …]`, whose real points carry the product topology on `ℝ^ℕ`, which is not
locally compact.
Both `G` and `M` are assumed affine and locally of finite type here.
`realDetection` and `realOrbitalPairing` raise the heartbeat limit for
elaboration.
