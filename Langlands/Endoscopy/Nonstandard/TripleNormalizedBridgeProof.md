# From normalized transfer for compatible kernels to stable sum transfer: proof

`Langlands.Endoscopy.Nonstandard.tripleNormalizedBridge` proves
`TripleNormalizedBridgeStatement` (module
`Langlands.Endoscopy.Nonstandard.TripleNormalizedBridge`). It assumes
`LieKernel.DiscriminantRatioStatement`, `LieKernel.CartanExponentialExistsStatement`,
and, for every nonstandard triple `T : Triple A B` and all ambient Haar measures
`dg`, `dh`, a character `ψ` and kernels `P`, `Q` with these ambient measures that
satisfy `LieKernel.NonstandardCompatible` and `LieTrace.NormalizedTransfer`. From
these it derives `TripleSumTransferStatement`. The mathematics of the two
normalizations is explained on the page of the statement. The proof follows that
outline and makes each scalar explicit.

## Measure-theoretic lemmas

- `StableFamily.sum_smul`: if `g = c • f` pointwise, then `D.sum g = c * D.sum f`,
  because each orbital integral is linear in the test.
- `centralizerLie_locallyCompactSpace`: a rational Lie centralizer is locally
  compact. The Lie algebra is homeomorphic to `Fin n → F` through a coordinate
  equivalence, and the centralizer is the kernel of a continuous linear map, so it
  is closed.
- `nnreal_eq_of_smul_eq`: if an additive Haar measure `m` on a locally compact
  group equals both `b • n` and `c • n` with `c ≠ 0`, then `b = c`. The proof
  evaluates on a compact neighbourhood of `0`, where `m` is positive and finite.
- `isAddHaarMeasure_map_of_smul`: if `m₁ = b • dV` with `b ≠ 0` and the
  push-forward of `m₁` along an a.e.-measurable map `e` is an additive Haar measure
  `m₂`, then `dV.map e = b⁻¹ • m₂` is an additive Haar measure
  (`Measure.IsAddHaarMeasure.nnreal_smul`). This needs measurable translations of
  the target.
- `nnreal_eq_of_map_smul`: in the same situation, if also `m₂ = c • dV.map e` with
  `c ≠ 0` and the target is locally compact, then `b = c`. Push `m₁ = b • dV`
  forward with `Measure.map_smul` to get `m₂ = b • dV.map e`, then apply
  `nnreal_eq_of_smul_eq`.
- `cartanEquiv_measurable`: a linear isomorphism `e : Cartan G x ≃ₗ[F] Cartan H y`
  of rational Lie centralizers is measurable. By `LinearMap.exists_extend` the
  composite of `e` with the inclusion of `Cartan H y` extends to a linear map of
  the ambient Lie algebras. That map is continuous for the module topologies
  (`IsModuleTopology.continuous_of_linearMap`), hence Borel measurable, and `e` is
  its restriction.
- `cartan_measurableConstVAdd`: translations of `Cartan G x` are measurable,
  because they are restrictions of continuous translations of the Lie algebra.

The last two lemmas use the instances of `LieKernel.Instances`, which are the
instances used in `LieKernel.CompatibleAt`.

## Scalars on one orbit

Let `D` be an orbit measure datum (`OrbitMeasures dg x`) at a regular point `x`,
and let `P` be a kernel with `P.dg = dg`.

- `orbitMeasures_scalar`: there is `b ≠ 0` with `D.dt = b • (P.measures x hx).dh`
  and `b • D.dq = (P.measures x hx).ν`. The torus is closed in the
  second-countable, locally compact group of rational points, so it is locally
  compact and second countable. Two right-invariant Haar measures on it differ by
  a scalar (`QuotientIntegration.exists_eq_smul_of_isMulRightInvariant`). For the
  quotient measures, `IsCompatible.smul_eq_smul` (module
  `Langlands.Analysis.Local.QuotientCompatibleScaling`) gives the inverse scaling.
- `orbitMeasures_lie`: if `D.dt = b • dt` with `b ≠ 0`, and `dV` is an additive
  Haar measure on the centralizer in exponential correspondence with `dt`
  (`LieKernel.CartanExponential`), then `D.dV = b • dV`. By the homogeneity part of
  `CartanExponentialExistsStatement`, `b • dV` corresponds to `b • dt = D.dt`. By
  its uniqueness part, the Haar measure corresponding to `D.dt` is unique, and
  `D.dV` is one such measure.

## Comparison of the sums

`sum_eq_of_normalized` fixes a regular toral point `X`, matched families
`D : StableFamily dg X` and `E : StableFamily dh (T.lieMap X)` with
`T.MatchedMeasures D E`, both nonempty, and compatible kernels `P`, `Q`. It
assumes a constant `r > 0` with `lieDiscriminantFactor y = r * lieDiscriminantFactor x`
and `0 < lieDiscriminantFactor x` for all `x` in the class of `X` and `y` in the
class of `T.lieMap X`. If the normalized sums `∑ i, P.J (D.point i) f` and
`∑ j, Q.J (E.point j) h` agree, it concludes `D.sum f = r * E.sum h`.

1. The representatives are regular. This is part of `LieKernel.CompatibleAt` for
   each pair of representatives.
2. `orbitMeasures_scalar` gives scalars `b i` for the orbits of `D` (against `P`)
   and `b' j` for the orbits of `E` (against `Q`).
3. Fix `i`, `j`. The matched measures give an identification `e` with
   `T.IdentifiesCentralizers` that carries the centralizer measure of `D` at `i` to
   that of `E` at `j`. Compatibility gives an identification `e'` with the same
   property and a Haar measure `dV` that corresponds to the torus measure of `P`,
   while `dV.map e'` corresponds to the torus measure of `Q`.
   `identifiesCentralizersUnique` (module
   `Langlands.Endoscopy.Nonstandard.TripleIdentificationProof`) gives `e = e'`.
   Then `orbitMeasures_lie` gives `D.dV_i = b i • dV`, and
   `isAddHaarMeasure_map_of_smul` shows that `dV.map e` is an additive Haar
   measure. Applying `orbitMeasures_lie` again gives `E.dV_j = b' j • dV.map e`.
   `nnreal_eq_of_map_smul` then gives `b i = b' j`, with `cartanEquiv_measurable`
   for the measurability of `e`.
4. So all `b i` and `b' j` equal one scalar `β`. By the ratio hypothesis, all
   discriminant factors on the side of `A` equal one value `a`, and all on the
   side of `B` equal `r * a`.
5. Unfolding `Kernel.J` at a regular point gives the factor times the orbital
   integral for `(P.measures x hx).ν = β • D.dq_i`. So
   `P.J (D.point i) f = (a * β) * O_i(f)` and
   `Q.J (E.point j) h = (r * a * β) * O_j(h)`, where `O` denotes the orbital
   integrals of `StableFamily.sum`. Summing these and cancelling the nonzero
   factor `a * β` gives `D.sum f = r * E.sum h`.

`exists_discriminant_ratio` extracts the constant `r` and its two properties from
`DiscriminantRatioStatement`.

## Proof of the statement

Given the premises, a triple `T` and measures `dg`, `dh`, take `ψ`, `P`, `Q` from
the kernel premise and `r` from `exists_discriminant_ratio`. For tests `f`, `h`
with `LieTrace.NormalizedMatches`, at a regular toral point with nonempty classes,
matched families are nonempty because their representatives cover the nonempty
classes. The orbit data of the families (`LieKernel.ofFamily`) are among the
transversals quantified in `NormalizedMatches`. So `sum_eq_of_normalized` gives
`D.sum f = r * E.sum h` for all matched families.

- Given `f`, normalized transfer gives `h'`. The test `r • h'` satisfies
  `D.sum f = r * E.sum h' = E.sum (r • h')` by `StableFamily.sum_smul`.
- Given `h`, normalized transfer gives `f'`. The test `r⁻¹ • f'` satisfies
  `D.sum (r⁻¹ • f') = r⁻¹ * (r * E.sum h) = E.sum h`.

This gives both directions of `LeviTriple.SumsMatch`, which is
`TripleSumTransferStatement`.
