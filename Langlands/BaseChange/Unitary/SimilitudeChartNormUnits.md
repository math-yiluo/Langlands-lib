# Chart multipliers of order zero are scalar norms

The module `Langlands.BaseChange.Unitary.SimilitudeChartNormUnits` proves a norm statement for
a `SimilitudeChartDatum`. An ordinary chart multiplier whose multiplier orders vanish is the
scalar norm of an extension chart multiplier. As a consequence, the scalar norm condition of
an ordinary chart point depends only on the orders of its multiplier.

This is the arithmetic input in the description of the norm map on the Hecke algebras of the
similitude groups with constrained multiplier in Kottwitz 1986 §4 (pp. 249–250) and Clozel
1990 §6.1 (printed pp. 282–285). In an unramified extension of local fields every unit is a
norm. Hence the image of the norm in the multiplier group is cut out by the orders of the
multiplier.

## Local fields

- `exists_norm_eq_of_ord_eq_zero`: take a finite extension `B / K` of nonarchimedean local
  fields whose normalized discrete valuation restricts to that of `K`. Then every unit `u` of
  `K` of order zero is `N_{B/K}(b)` for a unit `b` of `B` of order zero. The proof shows
  that the extension is a valuative extension with ramification index `1` and applies the
  Library's description of the norm subgroup of an unramified extension
  (`mem_normSubgroup_iff_of_localUnramified`). The order of `b` is computed by
  `normalizedUnitOrder_norm_of_unramified`: the order of a norm is the degree times the
  order.

## Chart data

- `SimilitudeChartDatum.exists_commonNorm_eq D u hu`: let `u` be a unit of `F₀` of order
  zero. Then `u` is the common norm `D.commonNorm s` of a unit `s` of the common étale
  algebra `L = ∏ⱼ Bⱼ` whose components all have order zero. Take `s = (b, 1, …, 1)` with
  `b` from `exists_norm_eq_of_ord_eq_zero` in one component. The norm of a product algebra
  is the product of the component norms (`Langlands.Global.AdelicFunctoriality.norm_pi`).
- `SimilitudeChartDatum.scalarsₑ_mem_Bₑ D s hs`: let `s` be a unit of `L` whose components all
  have order zero. Then the image of `s` in every extension multiplier group is the multiplier
  of a central point of the hyperspecial level, so `D.scalarsₑ s` lies in `D.Bₑ`. The proof
  uses compactness of powers (`ord_eq_zero_iff_hasCompactPowers`) and the continuity of the
  scalar ring maps, then `SimilitudeModel.exists_central_of_valuation_eq_one` and
  `valuation_upper_scalar_eq_one_iff`.
- `SimilitudeChartDatum.normOrdLattice D c` (definition): the image of the subgroup
  `(D.Qₑ c).map D.scalarNorm` of scalar norms of extension chart multipliers under the
  multiplier order homomorphism `D.multiplierOrdHom₀`. It is a subgroup of
  `Multiplicative (I → ℤ)`.
- `SimilitudeChartDatum.mem_map_scalarNorm_of_multiplierOrd₀_eq_zero D c hv hord`: let `v`
  be an ordinary chart multiplier in `D.Q₀ c` whose multiplier orders all vanish. Then `v`
  lies in `(D.Qₑ c).map D.scalarNorm`. For the constraint `one` the multiplier group is
  trivial. For the constraint `common`, `v` is the image of a scalar `u` of `F₀`. The order
  of `u` vanishes in one component field, so the valuation of `u` is `1`
  (`Langlands.LocalFieldRingHom.valuation_le_one_of_map`, applied to `u` and `u⁻¹`). Then
  `exists_commonNorm_eq`, `scalarsₑ_mem_Bₑ` and `scalarNorm_scalarsₑ` give the extension
  chart multiplier.
- `SimilitudeChartDatum.scalarNormCondition_of_mem_normOrdLattice D c γ h`: let `γ` be an
  ordinary chart point. Suppose the multiplier orders of `ν₀ γ` are those of a scalar norm `q`
  of an extension chart multiplier. Then `γ` satisfies `ScalarNormCondition c γ`, since
  `q⁻¹ ν₀ γ` has order zero and is a scalar norm by the previous lemma.

The last two theorems assume `[Nonempty I]` and `[NeZero n]`; `scalarsₑ_mem_Bₑ` assumes
`[NeZero n]`.
