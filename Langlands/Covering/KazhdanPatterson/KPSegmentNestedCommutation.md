# Commutation of nested segments

Kaplan, Lapid and Zou, Proposition 7.4 (printed p. 1083), asserts that products of the
representations `Z(Δ₁)` and `Z(Δ₂)` of two segments that are not weakly linked are irreducible;
its proof refers to Lapid and Mínguez, Lemma A.7, an induction on the lengths of the segments.
By `KPCuspidalSegment.areSeparated_or_contained_of_not_isWeaklyLinked` (module
`KPSegmentUnlinkedCases`), two such segments are separated or one is weakly contained in the
other. For nested segments this module runs an induction on length in the manner of Lemma A.7,
organized differently from the case division of that proof: when a member at one end of the
larger segment lies at distance at least two from the smaller one, that member is peeled off by
the steps of module `KPSegmentPeelStep`, whose avoidance hypotheses hold because of that
distance. The induction stops at four configurations, in which the smaller segment
reaches within one of both ends of the larger one; the commutation of `Z(Δ₁)` and `Z(Δ₂)` in
those configurations is a hypothesis (`hnear`) of the theorems here. The theorems are internal
lemmas toward Proposition 7.4, derived from the cited argument.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

## Setting

`K s` is a central `rootsOfUnity n F`-cocycle on `GL_s(F)`, the cover of `GL_s(F)` is the
extension of `(K s).pointwiseMul (determinantTwist H c)`, `D s` gives it the topology of a local
split extension, and `ε` is a faithful character of `rootsOfUnity n F`. A cuspidal segment
`Δ = [a, b]_ρ` has start `a = Δ.val.start` and `Δ.val.length = b - a + 1` positions;
`Δ.weakClassAt x` (module `KPSegmentSeparatedCommutation`) is the weak class of the point `x` of
its cuspidal line, the twist `ρ ν_ρ ^ x`. `Δ₂.IsWeaklyContainedIn Δ₁` (module
`KPSegmentUnlinkedCases`) says that for some integer offset `k`,
`Δ₂.weakClassAt y = Δ₁.weakClassAt (y + k)` for all `y`, and, for `Δ₂ = [c, d]_{ρ'}`,
`a ≤ c + k` and `d + k ≤ b`. `KPSegmentsCommute hn hA K H c D ε Δ₁ Δ₂` (module
`KPSegmentCommutation`) says that products of `Z(Δ₁)` and `Z(Δ₂)` in either order at the same
central character are irreducible and isomorphic.

The general theorems assume the properties of the family used by the peeling steps of module
`KPSegmentCommutation`: `KPProductCalculus` (module `KPProductExchangeStep`),
`KPJacquetInductionSupportCriterionFor` (module `KPSupportMatrixDiagonal`), `KPTensorFactorsFor`
(module `KPWeakCuspidalSupportUniform`), `KPSegmentSocleReversedHeadFor` (module
`KPSegmentSplitProducts`) and `KPSegmentSocleExistsFor` (module `KPSegmentCommutation`).

The hypothesis `hnear` of the main theorems reads: for all cuspidal segments `Δ₁ = [a, b]_ρ` and
`Δ₂ = [c, d]_{ρ'}` of the same rank and every integer `k` with
`Δ₂.weakClassAt y = Δ₁.weakClassAt (y + k)` for all `y`, `a ≤ c + k ≤ a + 1` and
`b - 1 ≤ d + k ≤ b`, `Z(Δ₁)` and `Z(Δ₂)` commute. (In Lean the last two bounds are stated with
lengths: `a + (b - a + 1) ≤ c + k + (d - c + 1) + 1` and `c + k + (d - c + 1) ≤ a + (b - a + 1)`.)
Up to the offset, these are the configurations `[c, d] = [a, b]`, `[a + 1, b]`, `[a, b - 1]` and
`[a + 1, b - 1]`.

## Declarations

- `KPCuspidalSegment.weakClassAt_injective Δ`: distinct points of the cuspidal line of `Δ` have
  distinct weak classes.
- `KPCuspidalSegment.eq_add_of_weakClassAt_eq hk h`: if
  `Δ₂.weakClassAt y = Δ₁.weakClassAt (y + k)` for all `y` (`hk`) and
  `Δ₂.weakClassAt y = Δ₁.weakClassAt x` (`h`), then `x = y + k`.
- `KPCuspidalSegment.areSeparated_initial_of_offset hk hstart`: under `hk`, if
  `a + 2 ≤ c + k`, then the one-member segment `[a, a]_ρ` (`Δ₁.initial 1`) and `Δ₂` are
  separated (`AreSeparated`).
- `KPCuspidalSegment.areSeparated_terminal_of_offset hk hqm hlast hend`: under `hk`, if
  `Δ₁.val.length = q + 1` and `d + k + 2 ≤ b` (stated as `c + k + (d - c + 1) + 2 ≤ a + (b - a + 1)`),
  then `[b, b]_ρ` (`Δ₁.terminal q`) and `Δ₂` are separated.
- `KPCuspidalSegment.avoid_start_of_offset hk hstart`: under `hk`, if `a + 1 ≤ c + k`, no member
  of `Δ₂` has the weak class of `ρ ν_ρ ^ a`, the first member of `Δ₁`.
- `KPCuspidalSegment.avoid_end_of_offset hk hqm hlast hend`: under `hk`, if
  `Δ₁.val.length = q + 1` and `d + k + 1 ≤ b`, no member of `Δ₂` has the weak class of the first
  member `ρ ν_ρ ^ b` of `Δ₁.terminal q`.
- `KPProductCalculus.segmentsCommute_of_isWeaklyContainedIn hcalc hcrit hfac hrev hex hsep
  Δ₁ Δ₂ hnear hrank hcont`: if `Δ₂.IsWeaklyContainedIn Δ₁` and `Δ₂.val.rank = Δ₁.val.rank`, then
  `Z(Δ₁)` and `Z(Δ₂)` commute. Besides the properties of the family listed above, it assumes that
  separated segments of the same rank commute (`hsep`) and a restricted form of `hnear`: the
  near configurations are required only for the given `Δ₂` and for segments `Δ₁'` in place of
  `Δ₁` with at most as many members as `Δ₁` (`Δ₁'.val.length ≤ Δ₁.val.length`), so that the
  theorem can serve inside an induction on the lengths.
- `KPProductCalculus.segmentsCommute_of_not_isWeaklyLinked hcalc hcrit hfac hrev hex hUnique
  hsep hnear Δ₁ Δ₂ hrank h`: under `KPReducibilityExponentUnique` (`hUnique`), `hsep` and
  `hnear`, cuspidal segments of the same rank such that `Δ₁` is not weakly linked with `Δ₂`
  (`IsWeaklyLinked`, module `KPSegmentRelations`) commute.

For the Kazhdan–Patterson covers (`K s = steinbergKPCocycle (hc s) (ψ s) n hn hA H 0`, with the
hypotheses `hζ`, `hH`, `hc`, `ψ`, `hψ` of `KPTwoSegmentProductStatement`):

- `kpSegmentsCommute_of_not_isWeaklyLinked_of_near hnear Δ₁ Δ₂ hrank h`: cuspidal segments of
  the same rank that are not weakly linked commute, provided `hnear` holds for these covers.

## Proofs

- `weakClassAt_injective`: the points `x` and `x'` are the first members of the one-member
  segments `Δ.interval x 1` and `Δ.interval x' 1`, which have the base, rank and exponent of
  `Δ`; `KPCuspidalSegment.start_add_eq_of_memberWeakClass_eq` (module `KPWeakClassScalarValues`)
  turns equal weak classes into equal starts.
- `eq_add_of_weakClassAt_eq`: `hk y` and `h` give `Δ₁.weakClassAt (y + k) = Δ₁.weakClassAt x`,
  and `weakClassAt_injective` applies.
- The separation and avoidance lemmas: an initial or terminal subsegment has the weak classes of
  `Δ₁` (`weakClassAt_initial`, `weakClassAt_terminal`) and members at natural offsets are points
  of the line (`memberWeakClass_eq_weakClassAt`); a coincidence of weak classes forces
  `x = y + k` by the previous lemma, which contradicts the bounds (`omega`).
- `segmentsCommute_of_isWeaklyContainedIn`: strong induction on the length of `Δ₁`, with `Δ₂`
  fixed. If `a + 2 ≤ c + k`, then `Δ₁` has length at least two and
  `KPProductCalculus.segmentsCommute_of_peel` applies: the avoidance hypothesis is
  `avoid_start_of_offset`, `Z([a, a]_ρ)` commutes with `Z(Δ₂)` by `hsep` and
  `areSeparated_initial_of_offset`, and `Z([a + 1, b]_ρ)` commutes with `Z(Δ₂)` by the induction
  hypothesis, since `Δ₂` is weakly contained in `[a + 1, b]_ρ` with the same offset. If
  `d + k + 2 ≤ b`, `KPProductCalculus.segmentsCommute_of_peelEnd` applies with `q = b - a`,
  symmetrically. Otherwise the bounds are those of `hnear`.
- `segmentsCommute_of_not_isWeaklyLinked`: by
  `KPCuspidalSegment.areSeparated_or_contained_of_not_isWeaklyLinked`, the segments are
  separated (`hsep`), or `Δ₂` is weakly contained in `Δ₁` (the previous theorem), or `Δ₁` is
  weakly contained in `Δ₂` (the previous theorem with the roles exchanged, then
  `KPSegmentsCommute.symm`).
- The family theorem instantiates the general one: `kpProductCalculus` with
  `kpProductAssociativity` and `kpOneBlockProduct`, `kpJacquetInductionSupportCriterionFor` with
  `kpJacquetInductionSupportCriterion`, `kpTensorFactorsFor_of_kp`,
  `kpSegmentSocleReversedHeadFor`, `kpSegmentSocleExistsFor`,
  `kpHilbertFamily_reducibilityExponentUnique`, and `kpSegmentsCommute_of_areSeparated` (module
  `KPSegmentUnlinkedCases`) for `hsep`.
