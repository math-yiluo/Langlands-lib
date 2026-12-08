# Rapid decay of wave packets of Eisenstein series

Module `Langlands.Global.AdelicWavePacketRapidDecayProof`, namespace `Langlands.Global`. It
proves

```lean
theorem delormeWavePacketRapidDecay : WavePacketRapidDecayStatement
```

with the statement exactly as defined in
[`AdelicWavePacketCompletenessReduction`](AdelicWavePacketCompletenessReduction.md), without
further hypotheses.

## The statement

Let `F` be a number field and `G` a connected reductive group over `F`, affine and locally of
finite type. Let `K` be a maximal compact subgroup of `G(𝔸)` with `P₀(𝔸)K = G(𝔸)` for some
minimal parabolic `P₀`, and let `rho` be a closed matrix embedding of `G`. Fix the smoothness
witness `hsmooth : SmoothOfRelativeDimension d G.X.hom`, which fixes the smooth atlas that makes
`G(F ⊗ ℝ)` a Lie group, and the commutator hypothesis
`hcalc : AdelicDifferentialCommutator F G hsmooth` for that atlas. Both enter only through the
notion of automorphic form used by `IsSquareIntegrableInducedForm`. Let `μG` be the measure on
`[G] = G(F)\G(𝔸)` induced by Haar measure on `G(𝔸)` and counting measure on `G(F)`
(`LeftCosetSpace.discreteQuotientMeasure (rationalSubgroup F G) _ Measure.haar`). Let `Θ` be a
wave packet in the sense of `IsWavePacket`,
`Θ(g) = ∫ ∑_j c_j(x) E_j(i e(x))(g) d(spectralMeasure n)(x)`. Its data are a presented parabolic
`P` with `P(𝔸)K = G(𝔸)`, linear coordinates `e : ℝⁿ ≃ 𝔞_P^*`, a finite family `v_j ∈ A^2_P`,
smooth compactly supported coefficients `c_j`, and functions `E_j`. Each `E_j` must satisfy two
conditions. First, there is one open dense set `D` of complex parameters containing the whole
unitary axis `i𝔞_P^*`, common to all `j` and all `g`, such that for each `j` and `g` the function
`λ ↦ E_j(λ)(g)` is meromorphic on the whole complex parameter space `𝔞_{P,ℂ}^*` and holomorphic on
`D` (`IsMeromorphicInCoordinatesOn`). In particular it has no poles on `i𝔞_P^*`. Second, `E_j`
agrees with the Eisenstein series `E(v_j, λ)` for sufficiently regular `Re λ`. Then for every
`m : ℕ` the function

`y ↦ Θ(y.out) · σ_{[G]}(y)^m`

is in `L²([G], μG)`, where `σ_{[G]} = rationalLogHeight F G rho` is the logarithmic height
`1 + log max(1, inf_{q ∈ G(F)} ‖q x‖_ρ)` on `[G]`.

This is P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023), 109107,
registered as `delorme-2023-spectral-theorem-langlands`, Proposition 5.4 (`Θ ∈ 𝒞([G])`, so
`|Θ| ≪_n σ_{[G]}^{-n} Ξ^{[G]}` for every `n`) combined with (2.10)
(`∫_{[G]} (1 + σ_{[G]})^{-d_G} (Ξ^{[G]})² < ∞`). The correspondence between Delorme's
formulation and the Lean statement is explained in
[`AdelicWavePacketCompletenessReduction`](AdelicWavePacketCompletenessReduction.md).

## The proof

The theorem is a composition of three Library theorems; the module contains no other argument.

```lean
theorem delormeWavePacketRapidDecay : WavePacketRapidDecayStatement :=
  wavePacketRapidDecay_of_siegel wavePacketSiegelDecay siegelDominatedIntegrability
```

1. **The reduction.** `wavePacketRapidDecay_of_siegel`
   (module `Langlands.Global.AdelicWavePacketRapidDecaySiegelReduction`) proves
   `WavePacketSiegelDecayStatement → SiegelDominatedIntegrabilityStatement →
   WavePacketRapidDecayStatement`. Given Siegel data and an exponent `e` from the integrability
   statement, it applies the Siegel-set decay with exponent `m + e`. The function
   `(‖Θ‖ σ_{[G]}^m)² / (B² + 1)` is then measurable, left `G(F)`-invariant and bounded on every
   Siegel point with torus coordinate `a` by `siegelModulus(a) / adelicLogHeight^e`. So it is
   integrable on `[G]`, and `Θ σ_{[G]}^m` is in `L²`
   (see [the reduction](AdelicWavePacketRapidDecaySiegelReduction.md)).

2. **Siegel-set decay.** `wavePacketSiegelDecay`
   (module `Langlands.Global.AdelicWavePacketSiegelDecayProof`) proves
   `WavePacketSiegelDecayStatement`: every wave packet is continuous and left
   `G(F)`-invariant, and on every Siegel domain satisfies
   `‖Θ(x)‖ ≤ B · siegelModulus(a)^{1/2} / adelicLogHeight(x)^n` for every `n`. This is the
   estimate (5.2) in Delorme's proof of Proposition 5.4, obtained from uniform temperedness of
   Eisenstein series (Delorme, Proposition 4.1), the weak constant-term approximation on cones
   and the jointly continuous root-hyperplane form of the continuation of Eisenstein series
   (see [the Siegel-set decay](AdelicWavePacketSiegelDecayProof.md)).

3. **Siegel-dominated integrability.** `siegelDominatedIntegrability`
   (module `Langlands.Global.AdelicSiegelDominatedIntegrabilityProof`) proves
   `SiegelDominatedIntegrabilityStatement`: there are Siegel data and an exponent `d` such that
   every measurable left `G(F)`-invariant `f ≥ 0` with
   `f(x) ≤ siegelModulus(a) / adelicLogHeight(x)^d` on the Siegel points has finite integral
   over `[G]`. Together with the Siegel-set decay it replaces Delorme's (2.10). The statement
   is derived from E. Lapid, *On the Harish-Chandra Schwartz space of G(F)\G(A)*, §§1–2,
   registered as `lapid-2013-harish-chandra-schwartz-space-automorphic`. Its Lean proof uses
   the Library's reduction theory instead: a cover of `G(𝔸)¹` by finitely many right
   translates of a weak Siegel product, `G(𝔸) = A_G G(𝔸)¹`, Haar measure of Siegel sets and a
   lower bound of `adelicLogHeight` on the Siegel set
   (see [the integrability proof](AdelicSiegelDominatedIntegrabilityProof.md)).

The theorem depends only on the standard axioms `propext`, `Classical.choice` and
`Quot.sound`, as reported by the Lean environment's axiom inspection of
`Langlands.Global.delormeWavePacketRapidDecay`.
