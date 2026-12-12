# Levi charts of a θ-stable Cartan subgroup

Module `Langlands.Representation.RealReductive.InvariantIntegralLeviChart`.

Let `𝔥` be a θ-stable Cartan subalgebra with Cartan subgroup `H` of `⁰G`, and `P` a parabolic
pair whose split component is `𝔞 = 𝔥 ∩ 𝔭` (hypothesis `hSplit`), with Levi group `L = Z_G(A)`
(`P.leviGroup`) and compact Cartan subalgebra `𝔱 = 𝔥` of `L` (`P.leviCartan 𝔥`). The module
writes `H` and its exponential charts in the coordinates used by the Levi reduction of the
invariant integral (Wallach 1988, 7.4.10, printed pp. 249–250).

## Definitions

- `ParabolicPair.cartanDagger`, `cartanCompactPart'`, `cartanSplitPart'`: the Cartan involution
  `X ↦ X†` on `𝔥` and the parts `½(X − X†) ∈ 𝔨` and `½(X + X†) ∈ 𝔭` of `X ∈ 𝔥`.
- `ParabolicPair.cartanCompactProj`: `Y' ↦ Y'_𝔨`, a linear map from `𝔥 ∩ ⁰𝔤`
  (`cartanZeroLieAlgebra`) to `𝔱 ∩ ⁰𝔩`, the Lie algebra of the Cartan subgroup of `⁰L`.
- `ParabolicPair.cartanSplitProj`: `Y' ↦ Y'_𝔭`, a linear map from `𝔥 ∩ ⁰𝔤` to `𝔞 ∩ ⁰𝔤`
  (`splitZeroPart`).
- `ParabolicPair.splitToCartanZero`: the inclusion `𝔞 ∩ ⁰𝔤 ⊆ 𝔥 ∩ ⁰𝔤`.

## Main results

- `ParabolicPair.exists_leviZeroToSlice_mul_splitZeroExp`: under connected real points, every
  `h ∈ H` is `t · exp Y` with `t` in the Cartan subgroup of `⁰L` for `𝔱` and `Y ∈ 𝔞 ∩ ⁰𝔤`.
- `ParabolicPair.coe_cartanZeroExp_eq_mul`: `exp Y' = exp Y'_𝔨 · exp Y'_𝔭` in `G`, and
  `coe_cartanCompactProj_add_cartanSplitProj`: `Y' = Y'_𝔨 + Y'_𝔭`.
- `ParabolicPair.leviChart_mul_cartanZeroExp` (the chart identity):
  `(t · exp Y) · exp Y' = (t · exp Y'_𝔨) · exp (Y + Y'_𝔭)`.
- `ParabolicPair.leviCartanRootCharacter_eq`: for an imaginary root `α` and `h = t · exp Y`,
  `ξ_α(h)` is the root character of the Levi root `α|_𝔱` at `t`.
- `ParabolicPair.isNoncompactImaginaryCartanRoot_of_levi`: an imaginary root whose restriction
  to `𝔱` is a noncompact root of `L` is a noncompact imaginary root of `G`.
- `ParabolicPair.mem_leviRhoCoverRegularSet`, `mem_leviRhoCoverNoncompactRegularSet`: if `x` is
  regular in the ρ-cover of `H` (respectively no noncompact imaginary root character is `1` at
  `x`) and its Cartan coordinate is `t · exp Y`, then every lift `(t, w)` to the ρ-cover of the
  Cartan subgroup of `L` for `P.fullLeviPositiveSystem Φ` has the same property for `L`.

## Auxiliary results

Membership facts for the Lie algebra of `⁰G` (`mem_zeroGroupLieAlgebra_of_mem_lieZeroGroup`,
`exists_mem_lieZeroGroup_of_mem_zeroGroupLieAlgebra`, `cartanZeroToCartan_mem_lieZeroGroup`,
`cartanSplitPart'_mem_lieZeroGroup`, `splitZeroPart_mem_cartanZeroLieAlgebra`); the
exponentials of `L` and of `𝔥 ∩ ⁰𝔤` are that of `G` (`coe_leviGroup_exp`, `coe_cartanZeroExp_apply`);
exponentials of commuting vectors commute (`commute_exp`); `splitZeroExp_add`;
`mem_cartan_of_mem_splitPart` (`𝔞 ⊆ 𝔥 ∩ 𝔭`); imaginary roots vanish on `𝔞`
(`imaginaryRoot_apply_splitToCartanZero`) and their characters are trivial on `exp 𝔞`
(`cartanRootCharacter_splitToCartanZero`).

## Proof

The Levi coordinates come from the decomposition `H = (H ∩ K) · exp(𝔥 ∩ 𝔭)` of the Cartan
subgroup (`cartanSubgroupStatement`) and the isomorphism of the Cartan subgroup of `⁰L` with
`H ∩ K` (`exists_zeroLeviCartanGroup_equiv`, `leviCartanGroupEquiv`). The exponential identities
follow from `X = ½(X − X†) + ½(X + X†)` and the commutativity of `𝔥`
(`commute_of_mem_thetaStableCartan`, `exp_add_of_commute`). For root characters,
`ξ_α(t · exp Y) = ξ_α(t) ξ_α(exp Y) = ξ_α(t)` since `α` vanishes on `𝔞`
(`cartanRootCharacter_eq_exp_of_coe_eq_exp`), and `ξ_α(t)` is the Levi root character of `α|_𝔱`
(`fullLeviCartanRootCharacter_eq`). For noncompactness, the root space of `α|_𝔱` maps into the
root space of `α` under the inclusion of the complexified Levi algebra
(`leviComplexInclusion_mem_cartanRootSpace_iff`), and the inclusion carries `𝔭_L` into `𝔭`. The
statements on regular points then follow root by root, since every root of `L` for `𝔱` is the
restriction of an imaginary root of `G`.
