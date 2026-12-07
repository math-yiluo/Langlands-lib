# Commutation of separated segments

Kaplan, Lapid and Zou prove the two-segment product formulas (Proposition 7.4, printed
p. 1083) for unlinked segments by the argument of Lapid and Mínguez, Lemma A.7, an induction on
the lengths of the two segments. This module carries out an induction of that kind for separated
segments, using the peeling steps of module `KPSegmentPeelStep`:
segments `Δ₁ = [a, b]_ρ` and `Δ₂ = [c, d]_{ρ'}` such that no member of either is weakly
equivalent (Definition 4.2, p. 1063) to a member of the other or to one of its two neighbours.
For such segments every peeling step of the induction is available and keeps the pieces
separated, so the induction reduces the claim to segments of length one. The definitions and
the theorem are internal to the proof of Proposition 7.4, derived from the cited argument; the
case of length one is a hypothesis of the theorem.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

## Setting

`K s` is a central `rootsOfUnity n F`-cocycle on `GL_s(F)`, the cover of `GL_s(F)` is the
extension of `(K s).pointwiseMul (determinantTwist H c)`, `D s` gives it the topology of a local
split extension, and `ε` is a faithful character of `rootsOfUnity n F`. A cuspidal segment
`Δ : KPCuspidalSegment …` (module `KPSegmentRelations`) is a segment presentation `[a, b]_ρ`
(module `KPSegment`) whose base `ρ` is irreducible and quasicuspidal and whose real number `s`
(with `ν_ρ = ν^s`) is the reducibility exponent of `ρ`; its members are the twists
`ρν_ρ^{a+i}`, `i < b - a + 1`. `Δ.interval x l hl` (module `KPSegmentRelations`) is the segment
with the base and exponent of `Δ`, start `x` and length `l`. `kpWeakClassOf … π hπ` (module
`KPWeakCuspidalSupport`) is the weak class of an irreducible genuine representation `π`, tagged
by its rank, and `Δ.memberWeakClass i` (module `KPWeakClassScalarValues`) is the weak class of
the twist `ρν_ρ^{a+i}`. `KPSegmentsCommute … Δ₁ Δ₂` (module `KPSegmentCommutation`) says that
products of `Z(Δ₁)` and `Z(Δ₂)` in either order at the same central character are irreducible
and isomorphic. The family hypotheses `hcalc`, `hcrit`, `hfac`, `hrev` and `hex` are those of
`KPProductCalculus.segmentsCommute_of_peel` (module `KPSegmentCommutation`).

## Declarations

- `kpWeakClassOf_eq_of_eq h hπ hπ'`: equal representations have equal weak classes.
- `KPCuspidalSegment.weakClassAt Δ x` (definition): the weak class of the twist `ρν_ρ^x` of the
  base of `Δ` at an integer coordinate `x`, defined as the weak class of the member of the
  one-member segment `Δ.interval x 1 Nat.one_pos`.
- `KPCuspidalSegment.memberWeakClass_eq_weakClassAt Δ i`:
  `Δ.memberWeakClass i = Δ.weakClassAt (Δ.val.start + i)`.
- `KPCuspidalSegment.weakClassAt_initial Δ hq x` and `KPCuspidalSegment.weakClassAt_terminal Δ hq
  x`: the initial and terminal subsegments `Δ.initial q hq`, `Δ.terminal q hq` (module
  `KPSegmentBaseAvoidance`) have the same `weakClassAt` as `Δ`.
- `KPCuspidalSegment.IsSeparatedFrom Δ₁ Δ₂` (definition): for all integers `x` with
  `a - 1 ≤ x ≤ b + 1`, where `Δ₁ = [a, b]_ρ`, and all integers `y` with `c ≤ y ≤ d`, where
  `Δ₂ = [c, d]_{ρ'}`, `Δ₂.weakClassAt y ≠ Δ₁.weakClassAt x`. In words: no member of `Δ₂` is
  weakly equivalent to a member of `Δ₁` or to `ρν_ρ^{a-1}` or `ρν_ρ^{b+1}`.
- `KPCuspidalSegment.AreSeparated Δ₁ Δ₂` (definition): `Δ₁.IsSeparatedFrom Δ₂` and
  `Δ₂.IsSeparatedFrom Δ₁`.
- `KPCuspidalSegment.AreSeparated.symm h`: separation is symmetric.
- `KPCuspidalSegment.IsSeparatedFrom.initial_left h hq hqm`,
  `KPCuspidalSegment.IsSeparatedFrom.terminal_left h hq`: if `Δ₁.IsSeparatedFrom Δ₂`, then an
  initial subsegment `Δ₁.initial q hq` (`0 < q ≤ b - a + 1`) or a terminal subsegment
  `Δ₁.terminal q hq` (`q < b - a + 1`) of `Δ₁` is separated from `Δ₂` in the same sense.
- `KPCuspidalSegment.IsSeparatedFrom.initial_right h hq hqm`,
  `KPCuspidalSegment.IsSeparatedFrom.terminal_right h hq`: if `Δ₂.IsSeparatedFrom Δ₁`, then
  `Δ₂.IsSeparatedFrom` holds for the initial and terminal subsegments of `Δ₁`.
- `KPCuspidalSegment.AreSeparated.initial h hq hqm` and
  `KPCuspidalSegment.AreSeparated.terminal h hq`: separated segments stay separated when `Δ₁` is
  replaced by an initial or terminal subsegment.
- `KPCuspidalSegment.IsSeparatedFrom.avoid_start h`: if `Δ₁.IsSeparatedFrom Δ₂`, no member of
  `Δ₂` has the weak class of `ρν_ρ^a`, the first member of `Δ₁`; this is the hypothesis `havoid`
  of `KPProductCalculus.segmentsCommute_of_peel`.
- `KPProductCalculus.segmentsCommute_of_areSeparated hcalc hcrit hfac hrev hex hbase Δ₁ Δ₂ hrank
  hsep`: if any two separated cuspidal segments of length one and the same rank commute
  (`hbase`), then any two separated cuspidal segments `Δ₁`, `Δ₂` of the same rank
  (`hrank : Δ₂.val.rank = Δ₁.val.rank`) commute: `KPSegmentsCommute … Δ₁ Δ₂`.

## Proofs

- `kpWeakClassOf_eq_of_eq` substitutes the equality.
- `memberWeakClass_eq_weakClassAt`: both sides are weak classes of twists of the base of `Δ` by
  real powers of `ν`, with exponents `s · (a + i)` and `s · ((a + i) + 0)`; after unfolding
  `KPSegment.member` and `KPCuspidalSegment.interval` and normalizing the casts, the exponents
  agree.
- `weakClassAt_initial` and `weakClassAt_terminal` hold by definition: the subsegments change
  only the start and the length.
- The four `IsSeparatedFrom` lemmas rewrite with `weakClassAt_initial` or
  `weakClassAt_terminal` and apply the hypothesis, after checking with `omega` that the ranges of
  coordinates of the subsegment lie in those of `Δ₁`.
- `avoid_start` rewrites both weak classes with `memberWeakClass_eq_weakClassAt` and applies the
  hypothesis at `x = a` and `y = c + l`.
- `segmentsCommute_of_areSeparated` is proved by strong induction on the sum `m` of the lengths.
  If `Δ₁` has length at least two, `KPProductCalculus.segmentsCommute_of_peel` applies with the
  avoidance from `avoid_start`; its hypotheses about `[a, a]_ρ` and `[a + 1, b]_ρ` follow from the
  induction hypothesis, since these pieces are separated from `Δ₂` and the sums of lengths are
  smaller. Otherwise, if `Δ₂` has length at least two, the same argument with the roles
  exchanged (`AreSeparated.symm`) gives `KPSegmentsCommute … Δ₂ Δ₁`, and
  `KPSegmentsCommute.symm` gives the claim. If both have length one, `hbase` applies.
