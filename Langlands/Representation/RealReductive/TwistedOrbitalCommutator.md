# Twisted orbital integrals vanish on twisted commutators: proof

Module `Langlands.Representation.RealReductive.TwistedOrbitalCommutator`, namespace
`Langlands.RealReductive.RealReductiveGroup`. The theorem `twistedOrbitalCommutatorStatement R`
proves `TwistedOrbitalCommutatorStatement R` (module
`Langlands.Representation.RealReductive.TwistedOrbitalCommutatorStatement`) for every linear
real reductive group `R : RealReductiveGroup 𝔸 G`, with no further hypothesis. As there, `K` is
`R.maximalCompact`, `C_c^∞(G)` is `R.smoothTestFunctions`, and the model of `G` is
`I = 𝓘(ℝ, R.lieAlgebra)` with the exponential charts.

## Declarations

- `exists_smooth_cutoff_maximalCompact`: there are a smooth compactly supported `χ : G → ℝ` and
  an open set `U ⊇ K` with `χ = 1` on `U`.
- `testApply_one_eq_of_eqOn`: let `T` be an operator of `C_c^∞(G)` with
  `tsupport (T f) ⊆ tsupport f * K` for all `f`. If two test functions `f, g` agree on an open
  set `U ⊇ K`, then `testApply T f 1 = testApply T g 1` (`testApply` is defined in
  `Langlands.Representation.RealReductive.KFiniteDistributionIntegralExchange`).
- `twistedOrbitalCommutatorStatement R : TwistedOrbitalCommutatorStatement R`.

## Proofs

`exists_smooth_cutoff_maximalCompact`: `K` is compact (`R.isMaximalCompact.1`) and `G` is locally
compact, so `K ⊆ interior t` for a compact `t` (`exists_compact_superset`), and
`exists_contMDiffMap_one_nhds_of_subset_interior` gives `χ` equal to `1` on a neighbourhood of
`K` and to `0` off `t`.

`testApply_one_eq_of_eqOn`: `f − g` vanishes on `U`, so `tsupport (f − g) ⊆ Uᶜ`. If
`1 ∈ tsupport (T (f − g)) ⊆ tsupport (f − g) * K`, then `1 = s k` with `k ∈ K`, so
`s = k⁻¹ ∈ K ⊆ U`, a contradiction. Hence `T (f − g)` vanishes at `1`, and `testApply_sub`
concludes.

`twistedOrbitalCommutatorStatement`. Fix `θ`, `δ` with closed twisted class, `ν`, `a` and `ψ`;
`G` gets its Borel σ-algebra.

1. *The orbit measure on `G`.* The class `twistedClass ⊤ θ δ` is the range of
   `x ↦ x⁻¹ δ θ(x)`, so `isClosedEmbedding_twistedOrbitFunction_id` (module
   `Langlands.TraceFormula.TwistedOrbitClosedEmbedding`; `G` is Hausdorff, locally compact and
   σ-compact, `θ` continuous) makes the orbit map `o : I_δ \ G → G` a closed embedding. Let
   `μ = o_* ν`. As preimages of compact sets under `o` are compact, `μ` is finite on compact
   sets, and `∫_{I_δ \ G} F(o(q)) dν(q) = ∫_G F dμ` for continuous `F` (`integral_map`).
2. *Twisted invariance.* `o(q g) = g⁻¹ o(q) θ(g)`, so the invariance of `ν` under
   `rightTranslate _ g` (`MeasurePreserving.integral_comp`, `rightTranslate` being a
   homeomorphism) gives `∫ F(g⁻¹ z θ(g)) dμ(z) = ∫ F dμ` for continuous `F`.
3. *Integral exchange.* `IsIntegralExchange.of_mem_kFiniteDistributionAlgebra` gives
   `IsIntegralExchange μ a`.
4. *Cutoff.* With `χ`, `U` from `exists_smooth_cutoff_maximalCompact`, let
   `Φ(z, y) = χ(y) • (ψ(y⁻¹ z) − ψ(z θ(y)⁻¹))`. It is smooth on `G × G`, and its support lies
   in the compact set `((tsupport χ · tsupport ψ) ∪ (tsupport ψ · θ(tsupport χ))) × tsupport χ`,
   so it is a product test function.
5. *Locality.* By definition and `distributionPairing_eq_testApply`,
   `(a * ψ)(z) = testApply a (y ↦ ψ(y⁻¹ z)) 1`, and by `testApply_transport` and `θ⁻¹(1) = 1`,
   `(ψ * θ_* a)(z) = testApply a (y ↦ ψ(z θ(y)⁻¹)) 1`. The difference of these test functions
   agrees with `y ↦ Φ(z, y)` on `U`, so `testApply_one_eq_of_eqOn` (with the support property of
   `a`) gives `(a * ψ − ψ * θ_* a)(z) = testApply a (Φ(z, ·)) 1`, a continuous function of `z`.
6. *Conclusion.* By steps 1 and 5 and the exchange of step 3, the twisted orbital integral is
   `testApply a (y ↦ ∫ Φ(z, y) dμ(z)) 1`. For each `y`, step 2 with `g = y` and
   `F(w) = ψ(w θ(y)⁻¹)` gives `∫ ψ(y⁻¹ z) dμ(z) = ∫ ψ(z θ(y)⁻¹) dμ(z)` (both integrable,
   continuous with compact support), so `∫ Φ(z, y) dμ(z) = 0`, and `a` sends `0` to `0`.

## Sources

No printed source is followed. The argument is the change of variables of the Markdown page of
`TwistedOrbitalCommutatorStatement` (section "Why it holds"), carried out under the pairing
with `a` by the integral exchange of
`Langlands.Representation.RealReductive.KFiniteDistributionIntegralExchange`.
