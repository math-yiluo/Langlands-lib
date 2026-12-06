# Scalar values on the small centre separate weak classes of segment members

Kaplan, Lapid and Zou, Definition 4.2 (printed p. 1063), call two irreducible genuine
representations of a cover of `GL_r(F)` weakly equivalent when one is the twist of the other by
`χ ∘ det ∘ pr` for a character `χ` of `F^×` with `χ^n = 1`. Such a twist does not change the
scalar by which the lift of a central element `a^n I` acts (Remark 4.4 and (4.3c),
pp. 1062–1064), because `det(a^n I) = (a^r)^n` is an `n`-th power. The members of a segment
(Definition 7.1, p. 1082) are the twists `ρν^{s(start+i)}` of its base `ρ` at the natural offsets
`i` from `0` to `length - 1`; the Library twist `Δ.val.member i` continues the same formula to
every natural offset, beyond the endpoint. On these twists the norm of the scalar is a strictly
monotone function of the integer coordinate `start + i` on the cuspidal line of `ρ` when
`|a| < 1`. Hence, for two presentations with the same base isomorphism class, rank and
reducibility exponent, twists with the same weak class have the same coordinate `start + i`,
and within one presentation distinct offsets give distinct weak classes. This is an internal
lemma, derived from the cited definitions: weak cuspidal supports of products of segment representations are multisets of
weak classes of segment members, and the lemma lets such supports be compared position by
position, as needed toward Proposition 7.4 (p. 1083).
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

## Setting

`K s` is a central `rootsOfUnity n F`-cocycle on `GL_s(F)`, and the cover of `GL_s(F)` is the
extension of `(K s).pointwiseMul (determinantTwist H c)`. `D s` gives this extension the
topology of a local split extension, and `ε` is a faithful character of `rootsOfUnity n F`.
`hn : (n : F) ≠ 0` and `hA : ∀ a : rootsOfUnity n F, a ^ n = 1`. The function
`scalarPowerClassValue … D n a` (module `KPScalarPowerValues`) assigns to the isomorphism
class of an irreducible genuine representation of the cover of `GL_r(F)` the scalar by which
the lift of `a ^ n I` acts. `kpWeakClassOf` (module `KPWeakCuspidalSupport`) is the weak
equivalence class `[π]`, tagged by the rank. For a cuspidal segment `Δ` (module
`KPSegmentRelations`), `Δ.val.member i` (module `KPSegment`) is the twist of the base at the
natural offset `i`, with integer coordinate `start + i`: the offsets `i < Δ.val.length`
enumerate the members of the segment, and larger offsets continue the same twist formula
beyond the endpoint. `Δ.memberClass i` and `Δ.baseClass` (module
`KPMultisegmentPrecedenceOrder`) are the rank-tagged isomorphism classes of `Δ.val.member i`
and of the base.

## Declarations

- `KPCuspidalSegment.memberWeakClass Δ i` (definition): the weak class
  `kpWeakClassOf … (Δ.val.member i) _` of the twist of the base of `Δ` at the natural offset
  `i`. For `i < Δ.val.length` it is the weak class of a member of the segment; it is defined
  for every `i : ℕ`, by the same twist formula beyond the endpoint.
- `scalarPowerClassValue_eq_of_kpWeakClassOf_eq hexp hπ hπ' h a`: if irreducible genuine
  representations `π` and `π'` of the covers of `GL_s(F)` and `GL_t(F)` have the same weak
  class, their scalar values at the lift of `a ^ n I` agree (the ranks agree, so both sides
  are scalar values on the same cover).
- `KPCuspidalSegment.memberScalarValue_eq_of_memberWeakClass_eq Δ Δ' h a`: twists at natural
  offsets of the bases of two cuspidal segments with the same weak class have the same scalar
  value.
- `KPCuspidalSegment.scalarNorm_congr hb hr he a t`: the function
  `t ↦ ‖scalar of the base‖ · (|a|^{n·rank})^{exponent · t}` describing the norm of the scalar
  along the cuspidal line agrees for two segments with the same base class, rank and
  reducibility exponent.
- `KPCuspidalSegment.norm_memberScalarValue_eq_of_memberWeakClass_eq h a`: the norms of the
  scalar values agree under equal weak classes of the twists.
- `KPCuspidalSegment.cast_start_add_eq_of_memberWeakClass_eq hb hr he h` and
  `KPCuspidalSegment.start_add_eq_of_memberWeakClass_eq hb hr he h`: if `Δ` and `Δ'` have the
  same base class, rank and reducibility exponent and their twists at natural offsets `i` and
  `j` have the same weak class, then `start Δ + i = start Δ' + j` (as real numbers, and as
  integers). Without the three hypotheses the coordinates need not agree:
  `KPCuspidalSegment.recenter Δ i` (module `KPSegmentRealRecenter`) takes the twist at offset
  `i` as the new base and sets the first index to `-i`, keeping the members of the segment. For
  instance, for a presentation with first index `1`, recentering at offset `0` gives a
  presentation whose first member has coordinate `0` in place of `1`, with the same
  representation class.
- `KPCuspidalSegment.eq_of_memberWeakClass_eq Δ h`: within one cuspidal segment, twists at
  natural offsets `i` and `j` with the same weak class satisfy `i = j`; in particular members at
  distinct positions have distinct weak classes.

## Proofs

- `scalarPowerClassValue_eq_of_kpWeakClassOf_eq`: an equality of weak classes is an equality
  of dependent pairs; its first components give `s = t`, and the second gives weak
  equivalence of `π` and `π'` through `Quotient.exact`. The Library lemma
  `scalarPowerClassValue_eq_of_weakEquivalence` then gives the equality of scalars.
- `memberScalarValue_eq_of_memberWeakClass_eq` applies the previous lemma to the two twists,
  using `hA` as the exponent hypothesis.
- `scalarNorm_congr` rewrites the base class, the rank and the exponent of `Δ` into those of
  `Δ'`.
- `cast_start_add_eq_of_memberWeakClass_eq` chooses `a` with `|a| < 1`
  (`exists_scalar_abs_lt_one`). The norm of the scalar of the twist at offset `i` is the
  value of the function of `scalarNorm_congr` at `start Δ + i`
  (`KPCuspidalSegment.norm_memberScalarValue`); the same holds for `Δ'` and `j`. Equal weak
  classes give equal norms, `scalarNorm_congr` identifies the two functions, and the function
  is strictly decreasing (`KPCuspidalSegment.scalarNorm_strictAnti`), hence injective.
- `start_add_eq_of_memberWeakClass_eq` casts the real equation back to the integers.
- `eq_of_memberWeakClass_eq` again chooses `a` with `|a| < 1` and uses that
  `i ↦ ‖scalar of the twist at offset i‖` is then strictly decreasing
  (`KPCuspidalSegment.memberScalarNorm_strictAnti`).
