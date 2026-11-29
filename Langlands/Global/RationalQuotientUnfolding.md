# Unfolding integrals over `[G] = G(F) \ G(𝔸)`

Module `Langlands.Global.RationalQuotientUnfolding` relates integrals over `G(𝔸)` with Haar
measure to integrals over `[G] = RationalQuotient F G` with the quotient measure
`rationalQuotientHaarMeasure F G`, and bounds `L²` norms on compact subsets of `G(𝔸)` of
functions pulled back from `[G]`. Throughout, `y.out` is the chosen representative of a coset
`y ∈ [G]`.

| Declaration | Content |
| --- | --- |
| `finite_rationalSubgroup_mem` | `G(F) ∩ C` is finite for compact `C` |
| `exists_tsum_indicator_le` | there is `N` with `#{q ∈ G(F) : q x ∈ C} ≤ N` for all `x`, for compact `C` |
| `tsum_mul_out` | `∑_{q ∈ G(F)} f(q (G(F) x).out) = ∑_{q ∈ G(F)} f(q x)` |
| `lintegral_eq_lintegral_tsum_out` | unfolding: `∫_{G(𝔸)} f = ∫_{[G]} ∑_{q ∈ G(F)} f(q y.out)` for measurable `f ≥ 0` |
| `exists_lintegral_compact_pullback_le` | `∫_K h(G(F) b) db ≤ N ∫_{[G]} h` for compact `K`, measurable `h ≥ 0` |
| `exists_eLpNorm_compact_pullback_le` | `‖1_K · w · (F ∘ pr)‖₂ ≤ (S² N)^{1/2} ‖F‖₂` for `F ∈ L²([G])` and `‖w‖ ≤ S` on `K` |
| `tsum_indicator_le_encard` | `#{q ∈ G(F) : q x ∈ C} ≤ #(G(F) ∩ C C⁻¹)`, for any set `C` |
| `lintegral_pullback_le_encard` | `∫_C h(G(F) b) db ≤ #(G(F) ∩ C C⁻¹) ∫_{[G]} h` for measurable `C` |
| `eLpNorm_pullback_le_encard` | `‖1_C · (F ∘ pr)‖₂ ≤ #(G(F) ∩ C C⁻¹)^{1/2} ‖F‖₂` for measurable `C` |

Counts are cardinalities in `ℕ∞` (`Set.encard`), cast to `ℝ≥0∞`.

## Proofs

`finite_rationalSubgroup_mem`: `G(F)` is discrete in `G(𝔸)` (`isDiscrete_rationalSubgroup`), so
its inclusion tends to the cocompact filter along the cofinite filter
(`Subgroup.tendsto_coe_cofinite_of_isDiscrete`); the preimage of a compact set is finite.

`tsum_indicator_le_encard` and `exists_tsum_indicator_le`: the sum of indicators is the
cardinality of `S = {q : q x ∈ C}`. If `q₀ ∈ S`, then `q ↦ q q₀⁻¹` is injective and maps `S` into
`G(F) ∩ C C⁻¹`, since `q q₀⁻¹ = (q x)(q₀ x)⁻¹`. For compact `C` the set `C C⁻¹` is compact and the
first lemma bounds this count by a fixed `N`.

`tsum_mul_out`: `(G(F) x).out = q₀ x` with `q₀ ∈ G(F)` (`out_mk_eq_rational_mul`); reindex the sum
by right multiplication with `q₀`.

`lintegral_eq_lintegral_tsum_out`: `G(F)` is countable (`LeftCosetSpace.countable_of_isDiscrete`)
and has a measurable fundamental domain (`LeftCosetSpace.isFundamentalDomain`), for which the
Library identifies `rationalQuotientHaarMeasure` with the pushforward of Haar measure restricted
to the domain (`rationalQuotientHaarMeasure_eq`). Mathlib's `IsFundamentalDomain.lintegral_eq_tsum''`
writes `∫ f` as `∫_{domain} ∑_q f(q x)`; the inner sum depends only on the coset by `tsum_mul_out`,
so it is the pullback of a measurable function on `[G]` (`measurable_from_quotient`), and
`lintegral_map` rewrites the integral over the domain as an integral over `[G]`.

The pullback bounds apply unfolding to `1_C(b) h(G(F) b)`: for each `y` the inner sum is
`#{q : q y.out ∈ C} · h(y)`, bounded by `N h(y)` or `#(G(F) ∩ C C⁻¹) h(y)`. The `L²` versions
apply these bounds to `h = ‖F‖²` (after bounding `‖w‖² ≤ S²` on `K`) and take square roots.

## Provenance

Unfolding an integral over a group to the quotient by a discrete subgroup is standard measure
theory; here it is derived from Mathlib's fundamental-domain integration and the Library's
description of `rationalQuotientHaarMeasure`. The counting bounds are elementary consequences of
the discreteness of `G(F)` in `G(𝔸)`.
