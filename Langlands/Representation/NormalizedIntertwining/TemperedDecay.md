# Spherical majorants for the intertwining integral of tempered blocks

This module, in the namespace `Langlands.NormalizedIntertwining.TemperedStrict`, proves the local
decay estimate behind the convergence of the standard intertwining integral `M(σ, χ)` for a block
shape `B` of `N = m + 1` with tempered blocks. It follows the module
`Langlands.Representation.NormalizedIntertwining.UnnormalizedDecay`, which proves the analogous
estimate for coefficients bounded by a constant (`weight_le_spherical`,
`isLocallyUniformQuotientDecayOn_singleton`). Here the coefficients of the inducing
representation on the block Levi subgroup `M` are bounded by `leviMajorant` of
`Langlands.Representation.NormalizedIntertwining.TemperedLeviCoefficientBound`, so the weight
`|δ_P^{1/2} χ| · leviMajorant` carries the extra factor `∏_i δ_{B_i}^{1/2 - ε}` of the blocks.

`F` is a `p`-adic field with the structure of its canonical topological data as local instances,
`q` its residue cardinality, `ϖ = uniformizerUnit F` the uniformizer used by the unnormalized
modules, and `χ` ranges over the unramified characters `unramifiedCharacters (leviNorms F B)` of
`M`.

## Contents

**Weighted degree.** `degree_eq_sum`: `∑_{a<b} (λ_a - λ_b) = ∑_a (n - 1 - 2a) λ_a`;
`rpow_degree_eq_prod` writes `Q^{x · degree λ}` as a product over the coordinates.

**Increments.** For `w : Fin (m+1) → ℝ≥0ˣ`, `increment w k = w_k / w_{k-1}` (`w_{-1} = 1`);
`increment_mul` and `shifted_mul` show it is multiplicative in `w`.
`prod_zpow_le_sphericalChar`: if all tail sums `S_k(λ) = ∑_{a ≥ k} λ_a` are `≤ 0` and
`(increment w k)⁻¹ ≤ β_k` for all `k`, then `∏_a w_a^{λ_a} ≤ ∏_k β_k^{-S_k(λ)}`, the value at `λ`
of the comparison character `sphericalChar β`. (Abel summation writes the left side as
`∏_k (increment w k)^{S_k(λ)}`.)

**Block majorants of Iwasawa factors.** `blockMajorant_eq`: the block majorant of `u ϖ^λ c`
(`u` upper unipotent, `c` integral) is `q^{-(1/2 - ε) degree λ}`. `block_projection_mem_upperUnipotent`,
`block_projection_mem_compactOpen` and `block_torusLevi` show that the diagonal blocks of the Levi
projection of an upper unipotent, integral or diagonal element of the parabolic are again upper
unipotent, integral or diagonal. Together, `leviMajorant_projection_eq`: if `q κ = u ϖ^λ k` with
`q ∈ P`, `κ, k` integral and `u` upper unipotent, the Levi majorant at the Levi projection of `q`
is `∏_i q^{-(1/2 - ε) degree(λ|_{block i})}`.

**The weight as a character.** `blockExponent B a = n_i - 1 - 2j` for the coordinate `a` in
position `j` of block `i`, `blockWeight F ε B a = q^{-(1/2 - ε) c_a}` with `c_a = blockExponent B a`,
and `prod_rpow_degree_eq` turns the product above into `∏_a blockWeight_a^{λ_a}`.
`temperedUnif F ε B χ a = omegaUnif F B χ a · blockWeight F ε B a`, where `omegaUnif F B χ a` is
the value of `|δ_P^{1/2} χ|` at the diagonal matrix with `ϖ` in place `a`.

```text
theorem temperedWeight_le_spherical (χ) (n : inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹))
    (q : B.parabolic F.Carrier) (κ : compactOpen F (m + 1))
    (hfac : (inversionSection F B σ n : GL_{m+1}) = q * κ) (β : Fin (m + 1) → ℝ≥0ˣ)
    (hβ : ∀ i, (increment (temperedUnif F ε B χ) i)⁻¹ ≤ β i) :
    ‖δ_P^{1/2}(proj q)‖ * (‖χ(proj q)‖ * leviMajorant F (ord_uniformizerUnit F) ε B (proj q)) ≤
      (spherical (ord_uniformizerUnit F) (sphericalChar β) (inversionSection F B σ n)).toReal
```

(displayed schematically; `proj` is the Levi projection of `B.generalSemidirectDecomposition`).
Proof: write the representative `n̄ = inversionSection F B σ n` as `u ϖ^λ k`
(`Iwasawa.exists_eq_exponent`). The factor `|δ_P^{1/2} χ|(proj q)` is `∏_a omegaUnif_a^{λ_a}`
(`omegaLevi_projection_eq`, `omegaLevi_apply`, `map_torus_eq_prod`), the Levi majorant is
`∏_a blockWeight_a^{λ_a}` (above), so the weight is `∏_a temperedUnif_a^{λ_a}`. Since `n̄` is
lower unipotent, all tail sums of `λ` are `≤ 0` (`tailSum_nonpos`), and
`prod_zpow_le_sphericalChar` bounds the weight by `sphericalChar β (λ)`, which is the spherical
function `spherical … (sphericalChar β)` at `n̄`.

**Region and majorant.** `temperedBeta F ε B c χ k = c · (increment (temperedUnif F ε B χ) k)⁻¹`
for a slack `c ∈ ℝ≥0ˣ`. `temperedRegion F ε B σ c` is the set of `χ` whose comparison character
`sphericalChar (temperedBeta F ε B c χ)` satisfies the Gindikin–Karpelevich root condition
`RootCondition` for `τ = B.blockPermutation σ⁻¹`; it is open (`isOpen_temperedRegion`, from
`isOpen_rootCondition`: the root values `rootValue_sphericalChar` depend continuously on the
`β_k`, which depend continuously on `χ` by `continuous_increment_inv`).
`temperedMajorant F ε B σ c χ₀` is the spherical function of `temperedBeta … χ₀` along the
representatives `decayRep F B σ` of the quotient; it is integrable for the inversion measure when
`χ₀ ∈ temperedRegion F ε B σ c` (`integrable_temperedMajorant`, from
`integrable_spherical_inversionSection`).

```text
theorem isLocallyUniformQuotientDecayOn_tempered (c : ℝ≥0ˣ) (hc : 1 < (c : ℝ))
    (χ₀ : unramifiedCharacters (leviNorms F B)) :
    IsLocallyUniformQuotientDecayOn B.generalSemidirectDecomposition
      (B.isClosed_unipotentSubgroup F.Carrier) (compactOpen F (m + 1)) (leviNorms F B)
      (targetRadical F B σ) (decayRep F B σ) (leviMajorant F (ord_uniformizerUnit F) ε B)
      (temperedMajorant F ε B σ c χ₀) {χ₀}
```

Proof: on the open neighbourhood `temperedNbhd F ε B c χ₀` of `χ₀`, where every
`(increment (temperedUnif χ) k)⁻¹` is `< c · (increment (temperedUnif χ₀) k)⁻¹`
(`temperedNbhd_mem_nhds`, using `c > 1`), the hypothesis of `temperedWeight_le_spherical` holds
with `β = temperedBeta … χ₀`, so the constant `1` works.

## Relation to the literature

This is the domination step in the proof that the intertwining integral converges absolutely and
locally uniformly when the inducing data is tempered and the parameter lies in the positive
chamber (J.-L. Waldspurger, *La formule de Plancherel pour les groupes `p`-adiques*, J. Inst.
Math. Jussieu 2 (2003), Proposition IV.2.1). Waldspurger's proof starts with the adjacent case
of a representation induced from the trivial character. There Lemma II.4.2 proves the
integrability by decomposing into shells, and Lemma II.4.3 obtains the Levi weight involving
Harish-Chandra's `Ξ^M` by averaging over `K ∩ M`. The argument implemented here is different. The bound on `M` is the pointwise majorant
`∏_i δ_{B_i}^{1/2 - ε}` of the Iwasawa torus part, which turns the weight into a character of the
Iwasawa exponent. The integrability step is then the Library's integrability of positive
unramified spherical functions over the inversion section under the Gindikin–Karpelevich root
condition (`integrable_spherical_inversionSection`, built on
`Langlands.Group.GL.PositiveIntertwiningSpherical`).

## Dependencies

Imports: `Langlands.Representation.NormalizedIntertwining.TemperedLeviCoefficientBound`
(`blockMajorant`, `leviMajorant`) and
`Langlands.Representation.NormalizedIntertwining.UnnormalizedDecay` (with the modules it imports:
`omegaUnif`, `omegaLevi`,
`increment`, `tailSum_nonpos`, `sphericalChar`, `spherical`, `RootCondition`, `decayRep`,
`inversionSection`, `inversionMeasure`, `integrable_spherical_inversionSection`).
`IsLocallyUniformQuotientDecayOn` is defined in
`Langlands.Representation.Plancherel.CompactIntertwiningQuotientDecay`.
