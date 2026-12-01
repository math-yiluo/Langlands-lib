# Prime sums of unitary Hecke characters near `s = 1`

Module `Langlands.Global.Factors.HeckePrimeSumLogLimit`, namespace
`Langlands.Global.HeckePrimeSum`. Let `F` be a number field and `ψ` a unitary Hecke character
of `F`. For a finite set `S` of finite places, the prime sum is

`primeSum ψ S σ = ∑_{v ∉ S} ψ_v(ϖ_v) q_v^(-σ)`.

The module proves that this sum divided by `log (1 / (σ - 1))` tends to `0` or `1` as
`σ → 1⁺`. It also contains the elementary estimates that compare logarithmic double series with
prime sums.

## Elementary estimates

- `two_le_residueCard`: `q_v ≥ 2`. `summable_residueCard_rpow`: `∑_v q_v^(-σ)` converges for
  `σ > 1`. Here `q_v` is the absolute norm of `v`, and the sum is
  `HeckeEulerProduct.summable_absNorm_rpow`. `norm_spectralPoint_ofReal`: for real `σ`,
  `|q_v^(-σ)| = q_v^(-σ)`.
- `summable_and_norm_sub_le`. Let `a(v, m)` be a double series over the places `v ∉ S` and the
  integers `m ≥ 0`, with `|a(v, m)| ≤ C (q_v^(-σ))^(m+1)`, `C ≥ 0` and `σ > 1`. Then the series
  is summable, and the part with `m ≥ 1` has norm at most `2 C ∑_v q_v^(-2)`. Indeed,
  `x = q_v^(-σ)` satisfies `x ≤ q_v^(-1) ≤ 1/2`, so `x^(m+2) ≤ q_v^(-2) 2^(-m)`, and the
  geometric series gives the bound `2 C q_v^(-2)` at each `v`.
- `tendsto_div_log_of_norm_sub_le`. Suppose `f(σ) / log (1 / (σ - 1)) → c` as `σ → 1⁺` and
  `|g(σ) - f(σ)| ≤ B` near `1⁺`. Then `g(σ) / log (1 / (σ - 1)) → c`, because
  `log (1 / (σ - 1)) → ∞`.

## Rank-one spectra

Let `T` be a rank-one (`GL_1`) cuspidal realization with central character `χ`, and `D` a
spectral presentation of `T`. Outside the exceptional set of `D`, the spectrum at `v` is the
single value `χ_v(ϖ_v)` (`Automorphic.RankOneHecke.rankOne_eigenvalues_eq`), so the `k`-th power trace is
`χ_v(ϖ_v)^k` (`rankOne_powerTrace_eq`). The proof uses
`CuspidalOperatorRealization.finiteUniformizerValue_eq_elementaryCoefficient`.

## The limit (`exists_tendsto_primeSum`)

**Statement.** For a unitary Hecke character `ψ` there are a finite set `T₀` of finite places
and `c ∈ ℕ` such that, for every finite `S ⊇ T₀`, `primeSum ψ S σ / log (1 / (σ - 1)) → c` as
`σ → 1⁺`. The proof gives `c ∈ {0, 1}`.

This is the case `GL_1 × GL_1` of Jacquet–Shalika II, (4.1). The Lean proof deduces it from
the Library's pair asymptotics `CuspidalPairLogAsymptoticsAt F`. That proposition is obtained
from `CuspidalPairLandauOrders.landauAsymptoticsReduction`,
`CuspidalPairPartialContinuation.partialPairContinuationReduction`,
`cuspidalPairAbsoluteConvergence` and `CuspidalPairPoles.cuspidalPairPole`.

1. Let `T₀ = RankOneHecke.cuspidal ψ` and `U₀ = RankOneHecke.cuspidal 1` be the rank-one
   cuspidal realizations of `ψ` and of the trivial character. Twist each by a unitary norm power
   `|·|^(i t₁)`, `|·|^(i t₂)`, so that it becomes trivial on the split centre
   (`NormPowerTwist.exists_unitaryNormPower_twist_isTrivialOnSplitCentre`). The twisted
   realizations `T₁`, `T₂` have the unitary central characters `|·|^(i t₁) ψ` and `|·|^(i t₂)`.
2. Choose spectral presentations `Q₁`, `Q₂` with irreducible admissible components, from
   `cuspidalIrreducibleAdmissibleFiniteSliceExistence` and
   `exists_presentation_of_finiteSlice`.
3. Let `θ = -(t₁ + t₂)`. At `σ + iθ`, the logarithmic Euler term of the pair `(Q₁, Q₂)` at
   `(v, m)` is `ψ_v(ϖ_v)^(m+1) q_v^(-(m+1)σ) / (m+1)`. This follows from the rank-one spectra
   and the identity `q^(-i t₁) q^(-i t₂) q^(-(σ + iθ)) = q^(-σ)` (`spectralPoint_shift`).
   Its terms with `m = 0` are the terms of `primeSum ψ S σ`. The others are bounded with
   `C = 1` as above, so the normalized pair series and the normalized prime sum have the same
   limit.
4. `CuspidalPairLogAsymptoticsAt F` gives the limit `1` of the normalized pair series in the
   self-pair case (`θ = 0` and `T₂` contragredient to `T₁`), and `0` otherwise. Take
   `T₀ = Q₁.exceptional ∪ Q₂.exceptional`, and let `c` be `1` or `0` accordingly.

The module does not decide which of the two cases occurs for a given `ψ`.

## Sources

- H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic forms
  II*, Amer. J. Math. 103 (1981), §4, (4.1), theorem on printed p. 805 (PDF p. 30): for
  unitary cuspidal `π`, `π'`, `l(σ, π × π') / log (1 / (σ − 1)) → δ_{π,π'}`. Registered
  `jacquet-shalika-1981-euler-ii`. The module uses the case of rank one.
