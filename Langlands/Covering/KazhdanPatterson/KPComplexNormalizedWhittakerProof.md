# The normalized Whittaker functional over `ℂ` does not vanish: proof

The module `Langlands.Covering.KazhdanPatterson.KPComplexNormalizedWhittakerProof` proves the
statement `Langlands.KazhdanPatterson.KPComplexNormalizedWhittakerStatement` of
`Langlands.Covering.KazhdanPatterson.KPComplexNormalizedWhittakerStatement`, as the theorem
`Langlands.KazhdanPatterson.kpComplexNormalizedWhittaker`.

The statement is the assertion in the proof of Corollary II.2.4 of D. A. Kazhdan and
S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), printed p. 122, over `ℂ`: for
`n ≥ 1`, `k ∈ ℤ^r`, a meromorphic continuation `Λ` of the Jacquet integral in the flat families for
`k` (`IsKPComplexJacquetContinuation`) and `s₀` in the closed dominant region
(`Re(sᵢ - sⱼ) ≥ 0` for `i < j`), there are a flat family `F` and `c ≠ 0` such that
`kpComplexNormalizedWhittakerFactor n k s · Λ s (F s)` tends to `c` as `s → s₀` within every domain
of holomorphy `U` of `s ↦ Λ s (F s)`.

## Route

Kazhdan and Patterson refer for this to F. Shahidi, *Whittaker models for real groups*, Duke
Math. J. 47 (1980), §2. The Lean proof does not follow that argument. It uses the special flat
family of `Langlands.Covering.KazhdanPatterson.KPComplexOpenCellSection`, supported in the open
Bruhat cell, whose Jacquet integral converges for every `s` and is entire
(`Langlands.Covering.KazhdanPatterson.KPComplexOpenCellJacquet`). For such a family the
normalized functional is a product of two functions continuous at `s₀`, and no analysis of the
Whittaker functional of a general section is needed.

## The proof

1. **The family.** `exists_jacquetIntegral_ne_zero k s₀` gives thresholds `ε > 0` and a smooth
   bump function `φ` such that `J(s) = kpComplexCoordinateJacquetIntegral (openCellSection k ε φ s)`
   is entire and `J(s₀) ≠ 0`. By `isKPComplexFlatFamily_openCellSection` the family
   `F = openCellSection k ε φ` is flat, and it is the family of the conclusion.
2. **The normalizing factor.** `continuousAt_kpComplexNormalizedWhittakerFactor` shows that the
   factor is continuous and nonzero at every `s₀` of the closed dominant region, for `n > 0`. In
   `Γ^n_ℂ` every `L`-factor `kpComplexLFactor (kᵢ - kⱼ) (sᵢ - sⱼ + j'/n)`, `1 ≤ j' < n`, evaluates
   `Gammaℂ` at a point of real part at least `1/n`. In the `L`-product every factor evaluates it at
   real part at least `1`. `Gammaℂ` is nonzero (`Gammaℂ_ne_zero_of_re_pos`) and complex
   differentiable (`differentiableAt_Gammaℂ_of_re_pos`) on the half plane `Re > 0`, so each factor
   is continuous and nonzero at `s₀` (`kpComplexLFactor_ne_zero`,
   `continuousAt_kpComplexLFactor`), and so are the finite products (`continuousAt_finset_prod'`)
   and the inverse of `Γ^n_ℂ`. The constant is `c = factor(s₀) · J(s₀) ≠ 0`.
3. **Identity theorem.** Let `U` be a domain of holomorphy of `s ↦ Λ s (F s)`. The continuation
   hypothesis gives a set `U₀` on which `s ↦ Λ s (F s)` is meromorphic and which agrees with `J` at
   the dominant points of `U₀`. `U₀` is open and dense, and the dominant region
   `kpComplexDominantRegion r` is open (`isOpen_kpComplexDominantRegion`) and nonempty
   (`kpComplexDominantRegion_nonempty`), so `V = kpComplexDominantRegion r ∩ U₀` is a nonempty open
   set. The entire function `J` is meromorphic on `ℂ^r` with domain of holomorphy `ℂ^r`
   (`isMeromorphicOn_univ_of_differentiable`). The identity theorem
   `IsMeromorphicOn.eq_of_eqOn_isOpen` (`Langlands.Analysis.Meromorphic.IdentityTheorem`) then gives
   `Λ s (F s) = J(s)` for every `s ∈ U`.
4. **The limit.** On `U` the normalized functional equals `factor(s) · J(s)`, which is continuous at
   `s₀` by steps 1 and 2. Hence it tends to `c` along `𝓝[U] s₀`.
