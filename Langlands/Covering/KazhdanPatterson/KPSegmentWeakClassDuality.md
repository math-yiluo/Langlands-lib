# Weak classes on the line of a dual segment

Module `Langlands.Covering.KazhdanPatterson.KPSegmentWeakClassDuality`.

## Mathematical origin

In the proof of Lemma A.7 of Lapid and Mínguez (Selecta Math. 2016, Appendix A), which Kaplan,
Lapid and Zou follow for the unlinked case of their Proposition 7.4 (*Classification of
irreducible representations of metaplectic covers of the general linear group over a
non-archimedean local field*, Represent. Theory 27 (2023), p. 1083), some configurations of two
segments are reduced to others "upon passing to the contragredient". For a cuspidal segment
`Δ = [a, b]_ρ` the dual segment is `Δ^∨ = [-b, -a]_{ρ^∨}` (Kaplan, Lapid and Zou, Proposition 7.2,
p. 1082), so passing to duals reverses the cuspidal line: the twist `ρ^∨ν_ρ^{-x}` on the line of
`Δ^∨` is the smooth dual of the twist `ρν_ρ^x` on the line of `Δ`. Weak equivalence
(Definition 4.2, p. 1063) is preserved by smooth duals. This module records the consequences for
the weak classes of the points of the lines, which the reduction needs. The lemmas are internal
to the proof of Proposition 7.4, derived from these cited facts.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

## Setting

`K s` is a central `rootsOfUnity n F`-cocycle on `GL_s(F)`, the cover of `GL_s(F)` is the
extension of `(K s).pointwiseMul (determinantTwist H c)`, `D s` gives it the topology of a local
split extension, and `ε` is a faithful character of `rootsOfUnity n F`; `ε.inverse` is the
inverse character, and the smooth dual `x.contragredient` of an `ε`-genuine representation `x` is
`ε.inverse`-genuine. `kpWeakClassOf … ε x hx` (module `KPWeakCuspidalSupport`) is the weak class
of an irreducible genuine representation `x`, tagged by its rank. For a cuspidal segment
`Δ : KPCuspidalSegment …` and an integer `x`, `Δ.weakClassAt x` (module
`KPSegmentSeparatedCommutation`) is the weak class of the twist `ρν_ρ^x` of the base of `Δ`, that
is, of the member of the one-member segment `Δ.interval x 1` on the line of `Δ`.
`Δ.contragredient` (module `KPCuspidalSegmentDuality`) is the dual cuspidal segment, for
`ε.inverse`.

## Declarations

- `kpWeakClassOf_contragredient_eq hx hy hx' hy' h`: let `x` and `y` be irreducible genuine
  representations (`hx`, `hy`) with irreducible smooth duals (`hx'`, `hy'`). If `x` and `y` have
  the same weak class for `ε`, their smooth duals have the same weak class for `ε.inverse`.
- `KPCuspidalSegment.weakClassAt_contragredient Δ x hv`: `Δ.contragredient.weakClassAt (-x)` is
  the weak class, for `ε.inverse`, of the smooth dual of the member of `Δ.interval x 1`, that is,
  of `(ρν_ρ^x)^∨`; `hv` says that this smooth dual is irreducible.
- `KPCuspidalSegment.weakClassAt_contragredient_eq h`: if `Δ.weakClassAt x = Δ'.weakClassAt y`,
  then `Δ.contragredient.weakClassAt (-x) = Δ'.contragredient.weakClassAt (-y)`.
- `KPCuspidalSegment.weakClassAt_contragredient_offset hk y`: if
  `Δ₂.weakClassAt y = Δ₁.weakClassAt (y + k)` for every integer `y`, then
  `Δ₂.contragredient.weakClassAt y = Δ₁.contragredient.weakClassAt (y + -k)` for every `y`.

## Proofs

- `kpWeakClassOf_contragredient_eq`: equal weak classes have equal rank tags, so `x` and `y` live
  on the same group. By `kpWeakClassOf_eq_iff` (module `KPSegmentSingletonCommutation`), equal
  weak classes of irreducible representations mean weak equivalence; the smooth duals are weakly
  equivalent by `IsKPWeaklyEquivalent.contragredient` (module `KPSegmentDualSupport`), and
  `kpWeakClassOf_eq_iff` turns this back into equal weak classes.
- `KPCuspidalSegment.weakClassAt_contragredient`: the member of `Δ.contragredient.interval (-x) 1`
  is, by unfolding the definitions of the members, of the intervals and of the dual segment, the
  (reversed-index) member of the dual of the one-member segment `Δ.interval x 1`; that member is
  irreducible by `KPSegment.member_isIrreducible` and isomorphic to the smooth dual of the member
  of `Δ.interval x 1` by `KPSegment.memberContragredientIso` (module
  `KPSegmentInductionDuality`). Weak classes of equal (`kpWeakClassOf_eq_of_eq`) and of isomorphic
  (`kpWeakClassOf_eq_of_iso`) irreducible representations agree.
- `KPCuspidalSegment.weakClassAt_contragredient_eq`: the irreducibility of the smooth duals of the
  two twists follows from `KPSegment.member_isIrreducible` for the dual one-member segments and
  `KPSegment.memberContragredientIso` (through `kpGenuine_isIrreducible_of_iso`); then
  `weakClassAt_contragredient` on both sides and `kpWeakClassOf_contragredient_eq` in between.
- `KPCuspidalSegment.weakClassAt_contragredient_offset`: `weakClassAt_contragredient_eq` applied
  to the hypothesis at `-y`, with `-(-y) = y` and `-(-y + k) = y + -k`.
