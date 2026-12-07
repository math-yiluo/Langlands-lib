# Unlinked segments are separated or nested on one line

Kaplan, Lapid and Zou, §7.1 (printed pp. 1082–1083), call two segments linked when their union
is a segment and neither contains the other, and weakly linked when a segment weakly equivalent
to the first is linked with the second. Proposition 7.4 (printed p. 1083) asserts that products
of the representations of two segments that are not weakly linked are irreducible; its proof
refers to Lapid and Mínguez, Lemma A.7, an induction on the lengths of the segments. The
Library's route to that statement organizes the induction by a case distinction of its own,
not the one in the proof of Lemma A.7: segments whose members are far apart (separated) and
segments one of which lies inside the other. This module makes that case distinction for the Library's
cuspidal segments (`KPCuspidalSegment`, module `KPSegmentRelations`), in terms of the weak
classes `KPCuspidalSegment.weakClassAt` of the points of their cuspidal lines (module
`KPSegmentSeparatedCommutation`). It also proves that separated segments of the same rank commute
for the Kazhdan–Patterson covers. The definition and the theorems are internal to the proof of
Proposition 7.4, derived from the cited definitions and argument.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

## Setting

`K s` is a central `rootsOfUnity n F`-cocycle on `GL_s(F)`, the cover of `GL_s(F)` is the
extension of `(K s).pointwiseMul (determinantTwist H c)`, `D s` gives it the topology of a local
split extension, and `ε` is a faithful character of `rootsOfUnity n F`. A cuspidal segment
`Δ = [a, b]_ρ` has start `a = Δ.val.start`, `Δ.val.length = b - a + 1` positions, an irreducible
quasicuspidal base `ρ` and the reducibility exponent `s = Δ.val.exponent` of `ρ`. For an integer
`x`, `Δ.weakClassAt x` is the weak class (`kpWeakClassOf`, module `KPWeakCuspidalSupport`) of
the twist `ρ ν ^ (s x)`, the point `x` of the cuspidal line of `Δ`. `Δ.lineClass x` (module
`KPSegmentIntervalSupport`) is the isomorphism class of the same twist.
`KPReducibilityExponentUnique hn hA K H c D ε` (module `KPSegmentAlignment`) says that an
irreducible genuine representation has at most one positive reducibility exponent;
`kpHilbertFamily_reducibilityExponentUnique` (module `KPMultisegmentHilbertFamily`) proves it for
the Kazhdan–Patterson covers.

## Declarations

- `KPReducibilityExponentUnique.eq_of_kpWeakClassOf_eq hUnique hs ht h`: under
  `KPReducibilityExponentUnique`, irreducible representations `x`, `y` with the same weak class
  and reducibility exponents `s`, `t` have `s = t`.
- `KPCuspidalSegment.weakClassAt_add_of_eq hUnique h t`: if
  `Δ₂.weakClassAt y = Δ₁.weakClassAt x`, then `Δ₂.weakClassAt (y + t) = Δ₁.weakClassAt (x + t)`
  for every integer `t`. One coincidence of weak classes identifies the two cuspidal lines up to
  a shift.
- `KPCuspidalSegment.IsWeaklyContainedIn Δ₂ Δ₁` (definition): there is an integer `k` such that
  `Δ₂.weakClassAt y = Δ₁.weakClassAt (y + k)` for every integer `y`, and, for `Δ₁ = [a, b]_ρ`
  and `Δ₂ = [c, d]_{ρ'}`, `a ≤ c + k` and `d + k ≤ b` (stated with lengths:
  `c + k + (d - c + 1) ≤ a + (b - a + 1)`).
- `KPCuspidalSegment.isLinked_interval Δ₂ p l hl htouch₁ htouch₂ hn₁ hn₂`: let `Δ₂ = [c, d]_ρ'`
  and let `[p, p + l - 1]` be an integer interval that meets `[c, d]` or is adjacent to it
  (`c ≤ p + l` and `p ≤ d + 1`) such that neither interval contains the other. Then the segment
  `Δ₂.interval p l hl` on the line of `Δ₂` is linked with `Δ₂` (`IsLinked`).
- `KPCuspidalSegment.isWeaklyLinked_or_contained_of_eq hUnique h htouch₁ htouch₂`: if
  `Δ₂.weakClassAt y = Δ₁.weakClassAt x` and, with `k = x - y`, the shifted interval
  `[c + k, d + k]` of `Δ₂` meets `[a, b]` or is adjacent to it, then `Δ₁` is weakly linked with
  `Δ₂` (`IsWeaklyLinked`), or `Δ₂.IsWeaklyContainedIn Δ₁`, or `Δ₁.IsWeaklyContainedIn Δ₂`.
- `KPCuspidalSegment.areSeparated_or_contained_of_not_isWeaklyLinked hUnique h`: if `Δ₁` is not
  weakly linked with `Δ₂`, then `Δ₁.AreSeparated Δ₂` (module `KPSegmentSeparatedCommutation`),
  or `Δ₂.IsWeaklyContainedIn Δ₁`, or `Δ₁.IsWeaklyContainedIn Δ₂`.

For the Kazhdan–Patterson covers (`K s = steinbergKPCocycle (hc s) (ψ s) n hn hA H 0`, with the
hypotheses `hζ`, `hH`, `hc`, `ψ`, `hψ` of `KPTwoSegmentProductStatement`):

- `KPCuspidalSegment.areSeparated_or_contained_of_not_isWeaklyLinked_kp`: the previous theorem,
  with `KPReducibilityExponentUnique` supplied by `kpHilbertFamily_reducibilityExponentUnique`.
- `kpSegmentsCommute_of_areSeparated Δ₁ Δ₂ hrank hsep`: separated cuspidal segments of the same
  rank (`hrank : Δ₂.val.rank = Δ₁.val.rank`) commute (`KPSegmentsCommute`, module
  `KPSegmentCommutation`): products of `Z(Δ₁)` and `Z(Δ₂)` in either order at the same central
  character are irreducible and isomorphic.

## Proofs

- `eq_of_kpWeakClassOf_eq`: equal weak classes have equal ranks (`kpWeakClassOf_rank_eq`) and
  weakly equivalent representatives (`kpWeakClassOf_eq_iff`); a reducibility exponent of `x` is
  one of `y` (`IsKPReducibilityExponent.of_weakEquivalence`), and uniqueness applies.
- `weakClassAt_add_of_eq`: the points `x` and `y` are the members of the one-point segments
  `Δ₁.interval x 1` and `Δ₂.interval y 1`, whose reducibility exponents are those of `Δ₁` and
  `Δ₂` (`IsKPReducibilityExponent.realPowerTwist`); the previous lemma makes the exponents equal,
  to `s` say. Twisting both members by `ν ^ (s t)` keeps their weak classes equal
  (`kpWeakClassOf_realPowerTwist_congr`), and `KPCuspidalSegment.kpWeakClassOf_twist_member_zero`
  (module `KPSegmentSingletonCommutation`) identifies the twisted classes with
  `Δ₂.weakClassAt (y + t)` and `Δ₁.weakClassAt (x + t)`.
- `isLinked_interval`: both supports are images under `Δ₂.lineClass` of half-open integer
  intervals (`interval_support_eq_image_Ico`, `support_eq_image_Ico`), and `Δ₂.lineClass` is
  injective (`lineClass_injective`), so containment of supports is containment of intervals,
  which `omega` excludes. The union is the support of an interval segment on the line of `Δ₂`
  (`interval_support_union`, applied in the order of the two starts).
- `isWeaklyLinked_or_contained_of_eq`: `weakClassAt_add_of_eq` gives the shift `k` on all
  points. If one shifted interval contains the other, the conclusion is a weak containment (with
  shift `k` or `-k`). Otherwise the segment `δ₁ = Δ₂.interval (a - k) (b - a + 1)` on the line of
  `Δ₂` is weakly equivalent to `Δ₁`: by `KPCuspidalSegment.weakLabel_eq_iff` (module
  `KPMultisegmentWeakLabels`, with the exponent premise from
  `KPReducibilityExponentUnique.exponent_eq_of_isBaseWeaklyEquivalent`) it suffices that the
  lengths agree and that the first members have the same weak class, which is
  `Δ₂.weakClassAt (a - k) = Δ₁.weakClassAt a`. By `isLinked_interval`, `δ₁` is linked with `Δ₂`.
- `areSeparated_or_contained_of_not_isWeaklyLinked`: if the segments are not separated, the
  negation of `IsSeparatedFrom` in one of the two directions gives points `x` and `y` with equal
  weak classes and the adjacency bounds of the previous theorem (exchanging the roles of the
  points in the second direction); weak linkage is excluded by hypothesis.
- The family theorems instantiate the general ones: `kpProductCalculus` with
  `kpProductAssociativity` and `kpOneBlockProduct`, `kpJacquetInductionSupportCriterionFor` with
  `kpJacquetInductionSupportCriterion`, `kpTensorFactorsFor_of_kp`,
  `kpSegmentSocleReversedHeadFor`, `kpSegmentSocleExistsFor`, `kpCuspidalPairCriterionFor` and
  `kpIrreducibleProductCommutationFor` supply the hypotheses of
  `KPProductCalculus.segmentsCommute_of_areSeparated_of_pairCriterion`.
