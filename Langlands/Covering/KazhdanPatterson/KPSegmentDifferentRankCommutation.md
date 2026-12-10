# Commutation of segments whose bases have different ranks

Kaplan, Lapid and Zou, Proposition 7.4 (p. 1083), gives the irreducibility of the products of
segment socles when the segments are not weakly linked. Proposition 5.2(5) (p. 1069) gives
the isomorphism of the two product orders once one order is irreducible. Two segments with
cuspidal bases on covers of `GL_{d₁}(F)` and `GL_{d₂}(F)` with `d₁ ≠ d₂` are never weakly
linked. This module proves the commutation in that case using the length induction of
Lapid and Mínguez, Appendix A, Lemma A.7.

The induction is on the sum of the lengths, peeling off the first member of a segment of length
at least two. The peeling step of the module `KPSegmentPeelStep`
(`KPProductCalculus.segmentPeelStep`) assumes that the bases have the same rank. That assumption
enters only through the support computation `KPProductCalculus.kpWeakSupportInSegmentMembers` of
the module `KPProductWeakSupport`. The module `KPWeakCuspidalSupportUnique` proves the same
computation for bases of any ranks (`KPProductCalculus.kpWeakSupportInSegmentMembers_anyRanks`),
so the peeling step holds without the rank assumption. When the ranks differ, its avoidance
hypothesis holds automatically: a weak class records the rank of the cover
(`KPWeakClass` is a sigma type over the rank), so weak classes on covers of different ranks
differ. Two segments of length one commute by Kaplan, Lapid and Zou, Proposition 6.10(1), part (1)
of `KPTwoCuspidalProductStatement`, used through
`KPProductCalculus.segmentsCommute_of_ne_adjacent_of_length_eq_one` (module
`KPSegmentSingletonCommutation`). The isomorphism of the two orders comes from
`KPIrreducibleProductCommutationFor`.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

## Setting

`K s` is a central `rootsOfUnity n F`-cocycle on `GL_s(F)`. The cover of `GL_s(F)` is the
extension of `(K s).pointwiseMul (determinantTwist H c)`. `D s` gives this cover the topology of
a local split extension, and `ε` is a faithful character of `rootsOfUnity n F`. A cuspidal
segment `Δ = [a, b]_ρ` (`KPCuspidalSegment`) has the members `ρν_ρ^{a+i}`. Its base `ρ` is a
representation of the cover of `GL_d(F)`, where `d = Δ.val.rank`. `KPSegmentsCommute Δ₁ Δ₂`
(module `KPSegmentCommutation`) says that for all representations `Z₁ = Z(Δ₁)_{ω₁}` and
`Z₂ = Z(Δ₂)_{ω₂}` and every central character `ω`, the products of `(Z₁, Z₂)` and of `(Z₂, Z₁)`
at `ω` are irreducible and isomorphic. The hypotheses of the calculus-level theorems are the
following.

- `KPProductCalculus`: the product calculus of the family (module `KPProductExchangeStep`).
- `KPJacquetInductionSupportCriterionFor`: the support criterion for Jacquet modules of
  products (module `KPSupportMatrixDiagonal`).
- `KPTensorFactorsFor`: a metaplectic tensor product determines the weak classes of its factors
  (module `KPWeakCuspidalSupportUniform`).
- `KPSegmentSocleReversedHeadFor`: every `Z(Δ)_ω` is also the irreducible cosocle of a
  decreasing product `(ρν_ρ^b × ⋯ × ρν_ρ^a)_ω` (module `KPSegmentSplitProducts`).
- `KPSegmentSocleExistsFor`: every cuspidal segment has a representation `Z(Δ)_ω`.
- `KPCuspidalPairCriterionFor` and `KPIrreducibleProductCommutationFor`: module
  `KPSegmentSingletonCommutation`.

For the Kazhdan–Patterson covers all of them hold. The theorem `kpSegmentsCommute_of_rank_ne`
supplies them.

## Declarations

- `KPCuspidalSegment.memberWeakClass_ne_of_rank_ne`: if `Δ.val.rank ≠ Δ'.val.rank`, then
  `Δ.memberWeakClass i ≠ Δ'.memberWeakClass j` for all `i`, `j`.
- `KPCuspidalSegment.weakClassAt_ne_of_rank_ne`: if `Δ.val.rank ≠ Δ'.val.rank`, then
  `Δ.weakClassAt x ≠ Δ'.weakClassAt y` for all integers `x`, `y`.
- `KPProductCalculus.segmentPeelStep_anyRanks`: let `Δ₁ = [a, b]_ρ` with `a < b` and `Δ₂` be
  cuspidal segments, whose bases may have different ranks, such that no member of `Δ₂` has the
  weak class of `ρν_ρ^a`. Let `W` be irreducible and a product of `Z([a, a]_ρ)` and `Z(Δ₂)` in
  both orders, and `X` irreducible and a product of `Z([a + 1, b]_ρ)` and `Z(Δ₂)` in both orders.
  Then products of `Z(Δ₁)` and `Z(Δ₂)` in the two orders at the same character are irreducible
  and isomorphic. This is `KPProductCalculus.segmentPeelStep` without its hypothesis that the
  ranks are equal.
- `KPProductCalculus.segmentsCommute_of_peel_anyRanks`: for `Δ₁`, `Δ₂` as above, if
  `Z([a, a]_ρ)` and `Z([a + 1, b]_ρ)` each commute with `Z(Δ₂)`, then `Z(Δ₁)` commutes with
  `Z(Δ₂)`. This is `KPProductCalculus.segmentsCommute_of_peel` without its hypothesis that the
  ranks are equal.
- `KPProductCalculus.segmentsCommute_of_rank_ne`: under the hypotheses listed in the setting,
  cuspidal segments `Δ₁`, `Δ₂` with `Δ₂.val.rank ≠ Δ₁.val.rank` commute.
- `kpSegmentsCommute_of_rank_ne`: for the Kazhdan–Patterson covers (the cocycles
  `steinbergKPCocycle` with `H` the `n`-th Hilbert symbol or its inverse), cuspidal segments
  whose bases have different ranks commute.

## Proofs

- `KPCuspidalSegment.memberWeakClass_ne_of_rank_ne` and
  `KPCuspidalSegment.weakClassAt_ne_of_rank_ne`: the first component of a weak class is the rank
  of the cover, and that of `Δ.memberWeakClass i` and of `Δ.weakClassAt x` is `Δ.val.rank`.
  Equal classes would have equal first components.
- `KPProductCalculus.segmentPeelStep_anyRanks`: the proof of
  `KPProductCalculus.segmentPeelStep`, with the support statement for `X` obtained from
  `KPProductCalculus.kpWeakSupportInSegmentMembers_anyRanks` instead of
  `KPProductCalculus.kpWeakSupportInSegmentMembers`. `Z(Δ₁)` embeds into the product of
  `Z([a, a]_ρ)` and `Z([a + 1, b]_ρ)`, and it is a quotient of the reversed product
  (`KPProductCalculus.exists_initialSplit_product`,
  `KPProductCalculus.exists_terminalSplit_product_of_socle`). Every weak class in the weak
  cuspidal support of `X` is that of a member of `[a + 1, b]_ρ` or of `Δ₂`, so `X` avoids the
  class of `ρν_ρ^a`. The Jacquet module of the product of `Z([a, a]_ρ)` and `X` then has
  multiplicity one
  (`KPJacquetInductionSupportCriterionFor.isKPProductJacquetMultiplicityOne_of_concentrated`,
  module `KPSegmentBaseAvoidance`), and the exchange argument `KPProductCalculus.exchange` gives the conclusion.
- `KPProductCalculus.segmentsCommute_of_peel_anyRanks`: choose representations `Z([a, a]_ρ)` and
  `Z([a + 1, b]_ρ)` (`KPSegmentSocleExistsFor`) and irreducible products `W`, `X` of each with
  `Z(Δ₂)` in both orders at one character (`KPProductCalculus.exists_isKPCommutingProduct`).
  Then apply `KPProductCalculus.segmentPeelStep_anyRanks`.
- `KPProductCalculus.segmentsCommute_of_rank_ne`: strong induction on the sum `m` of the lengths,
  for all pairs with different ranks at once. If `Δ₁` has at least two members, peel its first
  member with `KPProductCalculus.segmentsCommute_of_peel_anyRanks`. The avoidance hypothesis is
  `KPCuspidalSegment.memberWeakClass_ne_of_rank_ne`. The segments `[a, a]_ρ` and `[a + 1, b]_ρ`
  have the rank of `Δ₁` and smaller total length with `Δ₂`, so the induction hypothesis applies.
  Otherwise, if `Δ₂` has at least two members, do the same with the roles exchanged and use
  `KPSegmentsCommute.symm`. If both have one member, apply
  `KPProductCalculus.segmentsCommute_of_ne_adjacent_of_length_eq_one`. Its hypotheses, that the
  member of each segment has the weak class of neither neighbour `ρν_ρ^{x±1}` of the member
  `ρν_ρ^x` of the other, hold by `KPCuspidalSegment.weakClassAt_ne_of_rank_ne`.
- `kpSegmentsCommute_of_rank_ne`: apply `KPProductCalculus.segmentsCommute_of_rank_ne` to the
  instances for the Kazhdan–Patterson covers: `kpProductCalculus` with `kpProductAssociativity`
  and `kpOneBlockProduct`, `kpJacquetInductionSupportCriterionFor` with
  `kpJacquetInductionSupportCriterion`, `kpTensorFactorsFor_of_kp`,
  `kpSegmentSocleReversedHeadFor`, `kpSegmentSocleExistsFor`, `kpCuspidalPairCriterionFor` and
  `kpIrreducibleProductCommutationFor`.
