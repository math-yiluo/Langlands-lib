# Integrals over `R(F) \ G(𝔸)` in the Iwasawa coordinates of a larger parabolic subgroup

Module `Langlands.Global.AdelicStandardFamilyLeviWeightIntegral`, namespace
`Langlands.Global.StandardParabolicFamily`.

## Purpose

The factorization of `I_Q` through the Levi integral (Lapid, *On Arthur's asymptotic inner
product formula of truncated Eisenstein series*, 2011, §7, p.324) integrates the `R`-term of
`I_Q` over `R(F) \ G(𝔸)¹` using the Iwasawa decomposition of the larger parabolic subgroup
`Q ⊇ R`. This module specializes the integration formula of
`Langlands.Global.AdelicIwasawaLeviWeightIntegral` to that situation: for standard parabolic
subgroups `R ⊆ Q = M_Q U_Q` of a standard parabolic family, the discrete subgroup is `R(F)`,
its Levi part is the group of the points of `M_Q(F)` whose image in `G(𝔸)` lies in `R(F)`, and
its unipotent part is `U_Q(F)`.

## Statement

`integrable_and_integral_quotient_of_levi_weight`. Let `R ≤ Q` be indices of a standard
parabolic family, `K` a compact subgroup of `G(𝔸)`, `μ_M` a Haar measure of `M_Q(𝔸)` compatible
with the Haar measure of `G(𝔸)` for the Iwasawa decomposition of `Q`, `Γ` a discrete subgroup
of `G(𝔸)` whose elements are the rational points of `R` (`rationalImage`), and `Γ_M` a discrete
subgroup of `M_Q(F)` whose elements are the rational points of `M_Q` with image in `R(F)`. Let
`a : A → M_Q`, `f`, `Y`, `G₀`, `β`, `Θ` be as in
`ParabolicIwasawaMeasure.integrable_and_integral_quotient_of_levi_weight`, and `Φ` a measurable
function on `G(𝔸)`, left invariant under `Γ` and under `U_Q(𝔸)`, with
`δ_Q(m)⁻¹ Φ(m k) = Θ(Y(m)) G₀(k, m)` for `m ∈ M_Q(𝔸)`, `k ∈ K`. If `β(Y(m)) G₀(k, m)` is
integrable on `K × Γ_M \ M_Q(𝔸)`, then `Φ` is integrable on `Γ \ G(𝔸)` and

`∫_{Γ \ G(𝔸)} Φ = (∫ Θ) · ∫_{K × Γ_M \ M_Q(𝔸)} β(Y(m)) G₀(k, m)`.

## Proof

The hypotheses of the general formula are verified as follows.

* `Γ ⊆ G(F)` (`rationalImage_le_rationalSubgroup`) and `Γ ⊆ Q(𝔸)`, since `R(F) ⊆ Q(F)`
  (`rationalImage_le_of_range_le` and `le_iff_range_le`).
* The image of `Γ_M` lies in `Γ` by the hypothesis on `Γ_M`.
* The Levi component of an element of `Γ` lies in `Γ_M`: a point `x ∈ Q(𝔸)` with image `δ` in
  `R(F) ⊆ Q(F)` is `n m` with `n ∈ U_Q(F)` and `m ∈ M_Q(F)`
  (`exists_rationalRadical_mul_levi`), because the map `Q(𝔸) → G(𝔸)` is injective
  (`isClosedEmbedding_map`); the Levi retraction kills `n` and fixes `m`
  (`comp_leviRetraction_eq_one_iff`, `levi_comp_leviRetraction`); and the image of `m` is
  `n⁻¹ δ ∈ R(F)` since `U_Q(F) ⊆ R(F)` (`rationalImage_radical_le_of_le`).
* The unipotent part: an element of `U_Q(𝔸)` is a rational point of `U_Q`
  (`AdelicSubgroupPoints.rationalSubgroup`) if and only if it lies in `Γ`. One direction is
  `U_Q(F) ⊆ R(F)`; for the other, a rational point of `G` that lies in the adelic points of the
  closed subgroup `U_Q` is a rational point of `U_Q` (`rational_mem_adelicPoints_range_iff`).
* The chosen fundamental domain of `U_Q(F)` in `U_Q(𝔸)` has measure `1` for the normalized
  Haar measure (`isProbabilityMeasure_restrict_fundamentalDomain`).
