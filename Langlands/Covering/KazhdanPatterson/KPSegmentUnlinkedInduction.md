# The induction on lengths for unlinked segments

Module `Langlands.Covering.KazhdanPatterson.KPSegmentUnlinkedInduction`.

## Mathematical origin

Kaplan, Lapid and Zou prove the two-segment product formulas (Proposition 7.4 of *Classification
of irreducible representations of metaplectic covers of the general linear group over a
non-archimedean local field*, Represent. Theory 27 (2023), p. 1083) for segments that are not
linked by the argument of Lapid and Mínguez, Lemma A.7 (Selecta Math. 2016, Appendix A): an
induction on the sum of the lengths of the two segments. This module carries out that induction
for pairs of segments of the same rank one of which is weakly contained in the other, for all
coefficient characters at once, and combines it with the separated case to treat all pairs of the
same rank that are not weakly linked. Two inputs are hypotheses of the theorems here: the base
cases of Lemma A.7 with a one-member segment, stated as `KPSegmentSingletonBaseStatement`, and the
case of two weakly equal segments with at least two members (the first case in the proof of
Lemma A.7). The division of the pairs into separated, weakly nested and near configurations is the
Library's own way of organizing the induction (modules `KPSegmentUnlinkedCases` and
`KPSegmentNestedCommutation`), not the case division of the proof of Lemma A.7. The definitions
and theorems are internal to the proof of Proposition 7.4, derived from the cited argument. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

## Setting

`K s` is a central `rootsOfUnity n F`-cocycle on `GL_s(F)`, the cover of `GL_s(F)` is the
extension of `(K s).pointwiseMul (determinantTwist H c)`, `D s` gives it the topology of a local
split extension, and `ε` is a faithful character of `rootsOfUnity n F`. A cuspidal segment
`Δ : KPCuspidalSegment …` (module `KPSegmentRelations`) is a segment `[a, b]_ρ` with irreducible
quasicuspidal base `ρ` and the reducibility exponent of `ρ`; `Δ.val.start` is `a`,
`Δ.val.length` is `b - a + 1` and `Δ.val.rank` is the rank of `ρ`. `Δ.weakClassAt x` (module
`KPSegmentSeparatedCommutation`) is the weak class (Definition 4.2, p. 1063) of the twist `ρν_ρ^x`,
and `Δ.memberWeakClass i` (module `KPWeakClassScalarValues`) that of the member `ρν_ρ^{a+i}`.
`Δ₂.IsWeaklyContainedIn Δ₁` (module `KPSegmentUnlinkedCases`) says that for some integer offset
`k` the line of `Δ₂` is the line of `Δ₁` shifted by `k` (`Δ₂.weakClassAt y = Δ₁.weakClassAt
(y + k)` for every `y`) and, for `Δ₁ = [a, b]_ρ` and `Δ₂ = [c, d]_{ρ'}`, `a ≤ c + k` and
`d + k ≤ b`. `KPSegmentsCommute … Δ₁ Δ₂` (module `KPSegmentCommutation`) says that products of
`Z(Δ₁)` and `Z(Δ₂)` in either order at the same central character are irreducible and isomorphic.
`Δ.initial 1` and `Δ.terminal 1` (module `KPSegmentBaseAvoidance`) are `[a, a]_ρ` and
`[a + 1, b]_ρ`; `Δ.contragredient` (module `KPCuspidalSegmentDuality`) is the dual segment
`[-b, -a]_{ρ^∨}` for the inverse character `ε.inverse`.

The family hypotheses `hcalc` (`KPProductCalculus`), `hcrit`, `hfac`, `hrev`, `hhead` and `hex` are
those of `KPProductCalculus.segmentsCommute_of_peelTriple` (module `KPSegmentTriplePeel`); `hpair`
and `hcomm` are those of `KPProductCalculus.segmentsCommute_of_ne_adjacent_of_length_eq_one`
(module `KPSegmentSingletonCommutation`). For the Kazhdan–Patterson covers of parameter `c`
(the family of `KPTwoSegmentProductStatement`: for each `s`, the cover of `GL_s(F)` is the
extension of `(steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c)`
with `H` the Hilbert norm residue pairing or its inverse) they are supplied by `kpProductCalculus`,
`kpJacquetInductionSupportCriterionFor`, `kpTensorFactorsFor_of_kp`,
`kpSegmentSocleReversedHeadFor`, `kpSegmentHeadSupportFor`, `kpSegmentSocleExistsFor`,
`kpCuspidalPairCriterionFor` and `kpIrreducibleProductCommutationFor`, which the family theorems
below apply.

## Declarations

- `KPNestedCommuteBelow hn hA K H c D ε m` (definition): for all cuspidal segments `Δ₁` and `Δ₂`
  of the same rank with `Δ₂.IsWeaklyContainedIn Δ₁` and `Δ₁.val.length + Δ₂.val.length < m`,
  `KPSegmentsCommute … Δ₁ Δ₂`. It is the induction hypothesis on the total length.
- `KPProductCalculus.segmentsCommute_of_nearStart hcalc hcrit hfac hrev hhead hex ih Δ₁ Δ₂ k hm
  hrank hk h2 hs he`: let `Δ₁ = [a, b]_ρ` and `Δ₂ = [c, d]_{ρ'}` have the same rank (`hrank`),
  let the line of `Δ₂` be the line of `Δ₁` shifted by `k` (`hk`), let `Δ₂` have at least two
  members (`h2`), `c + k = a + 1` (`hs`) and `d + k ≤ b` (`he`, stated with lengths). If
  `KPNestedCommuteBelow … m` holds (`ih`) and the total length is at most `m` (`hm`), then
  `KPSegmentsCommute … Δ₁ Δ₂`.
- `KPProductCalculus.segmentsCommute_of_near hcalc hcrit hfac hrev hhead hex hpair hcomm hbase ih
  Δ₁ Δ₂ k hm hrank hk h₁ h₂ h₃ h₄ hfirst`: with `Δ₁`, `Δ₂`, `k`, `hm`, `hrank`, `hk`, `ih` as
  before, assume the near configuration `a ≤ c + k ≤ a + 1` (`h₁`, `h₂`) and `b - 1 ≤ d + k ≤ b`
  (`h₃`, `h₄`, stated with lengths), and that `Δ₂` has one member or `c + k = a + 1`
  (`hfirst`). Let `hbase` say that a one-member segment whose member is weakly equivalent to the
  `i`-th member of `Δ₁` commutes with `Δ₁` when `Δ₁` has two members, or three members and
  `i = 1` (the content of `KPSegmentSingletonBaseStatement` for the family). Then
  `KPSegmentsCommute … Δ₁ Δ₂`.
- `kpSegmentsCommute_of_near hζ H hH hn hA c hc ψ hψ D hbase ih ε Δ₁ Δ₂ k hm hrank hk h₁ h₂ h₃ h₄
  hne`: for the Kazhdan–Patterson covers, assume `KPSegmentSingletonBaseStatement` (`hbase`) and
  `KPNestedCommuteBelow … m` for every faithful character (`ih`). Let `Δ₁`, `Δ₂`, `k` be in a near
  configuration as in the previous statement, and not equal segments with at least two members
  (`hne`: not both `c + k = a` and equal lengths at least two). Then `KPSegmentsCommute … Δ₁ Δ₂`
  for `ε`.
- `kpNestedCommuteBelow hζ H hH hn hA c hc ψ hψ D hbase hequal m ε`: for the Kazhdan–Patterson
  covers, assume `KPSegmentSingletonBaseStatement` (`hbase`) and the equal-segments case
  (`hequal`: for every faithful character `ε` and every `m`, if `KPNestedCommuteBelow … ε m`
  holds, then two segments of the same rank with total length at most `m`, whose lines agree up
  to the shift `k`, with `c + k = a`, equal lengths and at least two members, commute). Then
  `KPNestedCommuteBelow … ε m` holds for every `m` and every `ε`.
- `kpSegmentsCommute_of_not_isWeaklyLinked_of_base hζ H hH hn hA c hc ψ hψ D hbase hequal ε Δ₁ Δ₂
  hrank h`: under the same two hypotheses, cuspidal segments `Δ₁` and `Δ₂` of the same rank that
  are not weakly linked (`¬ Δ₁.IsWeaklyLinked Δ₂`, module `KPSegmentUnlinkedCases`) satisfy
  `KPSegmentsCommute … Δ₁ Δ₂`.

## Proofs

- `segmentsCommute_of_nearStart`: `KPProductCalculus.segmentsCommute_of_peelTriple` peels the first
  member of `Δ₂`, with `Δ₁` as the other segment, and the result is turned around by
  `KPSegmentsCommute.symm`. Its hypotheses: the first members `ρ'ν^c` and `ρν^a` are not weakly
  equivalent, since by `hk` and `KPCuspidalSegment.weakClassAt_injective` this would give
  `c + k = a`; no member of `[c + 1, d]_{ρ'}` is weakly equivalent to `ρν^a`, likewise; and
  `[c, c]_{ρ'}` and `[c + 1, d]_{ρ'}` commute with `Δ₁` by `ih`, since both are weakly contained
  in `Δ₁` with the same offset `k` (`weakClassAt_initial`, `weakClassAt_terminal`) and have
  smaller total length with `Δ₁`.
- `segmentsCommute_of_near`: if `Δ₂` and `Δ₁` both have one member, they commute by
  `segmentsCommute_of_ne_adjacent_of_length_eq_one`: the near configuration gives `c + k = a`,
  so by `weakClassAt_injective` the member of `Δ₂` is weakly equivalent to neither neighbour of
  the member of `Δ₁`. If `Δ₂` has one member and `Δ₁` at least two, the near configuration forces
  `Δ₁` to have two members, or three with the member of `Δ₂` weakly equivalent to the middle one,
  and `hbase` applies with `i = c + k - a`. Otherwise `hfirst` gives `c + k = a + 1` and
  `segmentsCommute_of_nearStart` applies.
- `kpSegmentsCommute_of_near`: if `c + k = a + 1`, or `Δ₂` has one member, `segmentsCommute_of_near`
  applies with the family hypotheses supplied as described in the setting and `hbase`
  specialized to the family. Otherwise `c + k = a`, and
  `hne` forces `d + k = b - 1`. Then `kpSegmentsCommute_of_contragredient` (module
  `KPSegmentCommutationDuality`) reduces the claim to the dual segments for `ε.inverse`:
  `Δ₂^∨` has start `-d` and `Δ₁^∨` has start `-b`, the lines are related by the offset `-k`
  (`KPCuspidalSegment.weakClassAt_contragredient_offset`, module `KPSegmentWeakClassDuality`), and
  `-d - k = -b + 1`, so `segmentsCommute_of_nearStart` applies to the dual segments with `ih` at
  `ε.inverse`.
- `kpNestedCommuteBelow`: induction on `m`, for all faithful characters at once. For `m = 0` there
  is nothing to prove. For `m + 1`, pairs of total length below `m` are covered by the induction
  hypothesis; for total length `m`, `KPProductCalculus.segmentsCommute_of_isWeaklyContainedIn`
  (module `KPSegmentNestedCommutation`) reduces to separated pairs, which commute by
  `kpSegmentsCommute_of_areSeparated` (module `KPSegmentUnlinkedCases`), and to near
  configurations `Δ₂ ⊆ Δ₁'` with `Δ₁'` no longer than `Δ₁`. A near configuration of equal segments
  with at least two members is `hequal` with the induction hypothesis; the others are
  `kpSegmentsCommute_of_near` with the induction hypothesis.
- `kpSegmentsCommute_of_not_isWeaklyLinked_of_base`: by
  `KPCuspidalSegment.areSeparated_or_contained_of_not_isWeaklyLinked_kp`, the segments are
  separated, or one is weakly contained in the other. Separated segments commute by
  `kpSegmentsCommute_of_areSeparated`; a contained pair by `kpNestedCommuteBelow` at total length
  plus one, applied in the appropriate order and turned around by `KPSegmentsCommute.symm`.
