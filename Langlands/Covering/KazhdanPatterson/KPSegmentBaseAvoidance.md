# Avoiding the weak class of the beginning of a segment

Kaplan, Lapid and Zou prove the two-segment product formulas (Proposition 7.4, printed
p. 1083) by the argument of Lapid and Mínguez, Lemma A.7: for segments `Δ₁ = [a, b]_ρ` and
`Δ₂`, the representation `Z(Δ₁) × Z(Δ₂)` is compared with `ρν_ρ^a × (Z(⁻Δ₁) × Z(Δ₂))`, where
`⁻Δ₁ = [a + 1, b]_ρ`. The comparison needs the Jacquet multiplicity-one property of the pair
`(ρν_ρ^a, X)` for an irreducible subquotient `X` of `Z(⁻Δ₁) × Z(Δ₂)`. By the support criterion
(module `KPJacquetInductionSupportCriterionStatement`: the coordinate form of the geometric
lemma stated after KLZ Proposition 5.7, one input to Lemma 5.8), that property holds when the
weak cuspidal supports of the two factors are disjoint (Definition 4.2 for weak equivalence,
§5.4 for weak cuspidal supports). Disjointness requires that no member of `Δ₂` is weakly
equivalent to `ρν_ρ^a`, an assumption stronger than the condition of the final case of the
proof of Lemma A.7 (the first member of `Δ₁` is neither the first member of `Δ₂` nor its
predecessor). Under that assumption this module supplies the disjointness: the weak
class of `ρν_ρ^a` is not the weak class of any member of `⁻Δ₁`, so it is avoided by every `X`
whose weak cuspidal supports consist of weak classes of members of `⁻Δ₁` and of a segment not
containing that class. The mirrored comparison peels off the end instead: `Z(Δ₁) × Z(Δ₂)` is
compared with `(Z(Δ₁⁻) × Z(Δ₂)) × ρν_ρ^b`, where `Δ₁⁻ = [a, b - 1]_ρ`, and needs the pair
`(X, ρν_ρ^b)` in this order. For that pair the module shows that the weak class of `ρν_ρ^b` is not
the weak class of any member of `Δ₁⁻`, and that the multiplicity-one property holds when every
weak cuspidal support of the right factor consists of one class that `X` avoids. The statements
are internal lemmas derived from the cited definitions.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

## Setting

`K s` is a central `rootsOfUnity n F`-cocycle on `GL_s(F)`, the cover of `GL_s(F)` is the
extension of `(K s).pointwiseMul (determinantTwist H c)`, `D s` gives it the topology of a local
split extension, and `ε` is a faithful character of `rootsOfUnity n F`. A cuspidal segment
`Δ : KPCuspidalSegment …` (module `KPSegmentRelations`) is a segment presentation
`[a, b]_ρ` (module `KPSegment`) whose base `ρ` is irreducible and quasicuspidal.
`Δ.memberWeakClass i` (module `KPWeakClassScalarValues`) is the weak class of the twist of the
base at natural offset `i`; for `i < Δ.val.length` this is the member `ρν_ρ^{a+i}`.
`KPAvoidsWeakClass … X x` (module `KPQuasicuspidalPairSupport`) says that `x` lies in no weak
cuspidal support of `X`. `KPWeakSupportInSegmentMembers Δ₁ Δ₂ X` (module
`KPProductWeakSupport`) says that every class of every weak cuspidal support of `X` is the weak
class of a member of `Δ₁` or of `Δ₂`. `IsKPSegmentSocle … Δ ω Z` (module
`KPSegmentRepresentation`) says that `Z` is a representation `Z(Δ)_ω` of KLZ Proposition 7.2.

## Declarations

- `KPCuspidalSegment.terminal Δ q hq` and `KPCuspidalSegment.initial Δ q hq` (definitions):
  for a cuspidal segment `[a, b]_ρ`, the terminal subsegment `[a + q, b]_ρ` (for
  `q < b - a + 1`) and the segment `[a, a + q - 1]_ρ` (for `0 < q`), both with the same base, as
  cuspidal segments (`KPSegment.terminal`, `KPSegment.initial`). The segment
  `[a, a + q - 1]_ρ` is an initial subsegment of `[a, b]_ρ` only when `q ≤ b - a + 1`; for larger
  `q` it extends `[a, b]_ρ` beyond `b`. The lemmas below use it with `q = 1` (the one-member
  initial subsegment `[a, a]_ρ`) or with `0 < q < b - a + 1` (a proper initial subsegment).
- `KPCuspidalSegment.memberWeakClass_ne_of_start_add_ne hb hr he hne`: for two cuspidal
  segments with the same base class, rank and reducibility exponent, twists at offsets `i`, `j`
  with `start Δ + i ≠ start Δ' + j` have different weak classes.
- `KPCuspidalSegment.terminal_memberWeakClass_ne_zero Δ hq hq0 j`: for `q > 0`, no twist of
  the base of `[a + q, b]_ρ` at a natural offset has the weak class of `ρν_ρ^a`.
- `KPWeakSupportInSegmentMembers.kpAvoidsWeakClass hX h₁ h₂`: if
  `KPWeakSupportInSegmentMembers Δ₁ Δ₂ X` and no member of `Δ₁` or of `Δ₂` (offset
  `l : Fin Δ.val.shape.length`, below the length) has the weak class `x`, then `X` avoids `x`.
- `KPWeakSupportInSegmentMembers.kpAvoidsWeakClass_terminal hq hq0 hX h₂`: the case
  `Δ₁ := [a + q, b]_ρ` with `q > 0` and `x` the weak class of `ρν_ρ^a`, where only the
  hypothesis on the members of `Δ₂` remains.
- `KPJacquetInductionSupportCriterionFor.isKPProductJacquetMultiplicityOne_of_avoids hcrit hfac
  hd ht h hρ hcusp hXirr hX ω`: under the support criterion and the tensor-factor hypothesis,
  if the irreducible `X` avoids the weak class of the irreducible quasicuspidal `ρ`, the pair
  `(ρ, X)` satisfies `IsKPProductJacquetMultiplicityOne` for every central character `ω`.
- `KPJacquetInductionSupportCriterionFor.isKPProductJacquetMultiplicityOne_segmentStart hcrit
  hfac Δ ht h hXirr hX ω`: the same for `ρ := ρν_ρ^a`, the member of `Δ` at offset `0`.
- `kpWeakCuspidalSupportsDisjoint_pair_of_concentrated hd ht h hρx hX`: if every class of every
  weak cuspidal support of `ρ` equals `x` and `X` avoids `x`, the pair `(ρ, X)` has disjoint
  weak cuspidal supports (`KPWeakCuspidalSupportsDisjoint`).
- `KPJacquetInductionSupportCriterionFor.isKPProductJacquetMultiplicityOne_of_concentrated hcrit
  hd ht h hρ hρx hXirr hX ω`: under the support criterion, the same hypotheses with `ρ` and `X`
  irreducible give `IsKPProductJacquetMultiplicityOne` for `(ρ, X)`. Here `ρ` need not be
  quasicuspidal.
- `mem_isKPWeakCuspidalSupport_of_isIrreducibleSocle hfac hd hB hBd hρs hρc hτ hsoc hT hx`: let
  `Z` be the irreducible socle of the normalized induction of a metaplectic tensor product `τ`
  of irreducible quasicuspidal representations `ρs i`, all of the same rank `d`. Every class of
  every weak cuspidal support of `Z` is the weak class of some `ρs i`.
- `IsKPSegmentSocle.mem_isKPWeakCuspidalSupport hfac Δ hZ hT hx`: every class of every weak
  cuspidal support of `Z(Δ)_ω` is the weak class of a member of `Δ`.
- `IsKPSegmentSocle.initial_one_concentrated hfac Δ hZ`: every class of every weak cuspidal
  support of `Z([a, a]_ρ)_ω` is the weak class of `ρν_ρ^a`. This is the hypothesis `hρx` of the
  concentrated lemmas for `ρ := Z([a, a]_ρ)_ω`, which is a representation of the cover of
  `GL_{1·r}(F)` (the degree of `[a, a]_ρ`), not literally of `GL_r(F)`.
- `KPCuspidalSegment.initial_memberWeakClass_ne_terminal_zero Δ hq hqm hj`: for
  `0 < q < b - a + 1` and `j < q`, the twist at offset `j` of the initial subsegment
  `[a, a + q - 1]_ρ` does not have the weak class of `ρν_ρ^{a+q}`, the member at offset `0` of the
  terminal subsegment `[a + q, b]_ρ`.
- `KPWeakSupportInSegmentMembers.kpAvoidsWeakClass_initial hq hqm hX h₂`: if
  `KPWeakSupportInSegmentMembers [a, a + q - 1]_ρ Δ₂ X` and no member of `Δ₂` has the weak class
  of `ρν_ρ^{a+q}`, then `X` avoids that class.
- `kpWeakCuspidalSupportsDisjoint_pair_of_concentrated_right hd ht h hρx hX`: the same as
  `kpWeakCuspidalSupportsDisjoint_pair_of_concentrated` for the pair `(X, ρ)`, with `X` on the
  left (degree `t`, `t + d = N`).
- `KPJacquetInductionSupportCriterionFor.isKPProductJacquetMultiplicityOne_of_concentrated_right
  hcrit hd ht h hρ hρx hXirr hX ω`: the same as `isKPProductJacquetMultiplicityOne_of_concentrated`
  for the pair `(X, ρ)`.
- `IsKPSegmentSocle.terminal_last_concentrated hfac Δ hqm hlast hZ`: if `b - a + 1 = q + 1`, so
  that the terminal subsegment `[a + q, b]_ρ` is `[b, b]_ρ`, every class of every weak cuspidal
  support of `Z([b, b]_ρ)_ω` is the weak class of `ρν_ρ^b`. This is the hypothesis `hρx` of the
  `_right` lemmas for `ρ := Z([b, b]_ρ)_ω`, a representation of the cover of `GL_{1·r}(F)`.

## Proofs

- `terminal_memberWeakClass_ne_zero`: the terminal subsegment has the base class, rank and
  exponent of `Δ` by definition, and its start is `start Δ + q`. Since `q > 0`,
  `start Δ + q + j ≠ start Δ + 0`, and `memberWeakClass_ne_of_start_add_ne` applies; that lemma
  is the contrapositive of `KPCuspidalSegment.start_add_eq_of_memberWeakClass_eq`.
- `kpAvoidsWeakClass`: a class of a weak cuspidal support of `X` is the weak class of a member
  of `Δ₁` or of `Δ₂`, and neither equals `x`.
- `isKPProductJacquetMultiplicityOne_of_avoids` chooses a central character of `ρ`
  (`exists_centralCharacter_of_irreducible_localCover`) and applies
  `KPJacquetInductionSupportCriterionFor.multiplicityOne_quasicuspidal_pair`.
- `kpWeakCuspidalSupportsDisjoint_pair_of_concentrated` checks the two off-diagonal index pairs:
  a common class of a support of `ρ` and a support of `X` would be `x`, which `X` avoids.
- `isKPProductJacquetMultiplicityOne_of_concentrated` applies
  `KPJacquetInductionSupportCriterionFor.multiplicityOne_of_disjoint` with the disjointness
  above.
- `mem_isKPWeakCuspidalSupport_of_isIrreducibleSocle`: the induced representation of `τ` has
  quasicuspidal inducing data (`isKPLeviQuasicuspidal_of_isGenuineMetaplecticTensorProduct`)
  and contains `Z`, so `IsKPWeakCuspidalSupport.eq_of_size_eq` (module
  `KPWeakCuspidalSupportUniform`) identifies `T` with the multiset of weak classes of the
  `ρs i`.
- `IsKPSegmentSocle.mem_isKPWeakCuspidalSupport` applies the previous lemma to the tensor
  product and the socle witnessing `IsKPSegmentSocle`, with the blocks of `Δ.val.shape` all of
  size `rank` and `KPCuspidalSegment.factors_quasicuspidal` for quasicuspidality.
- `initial_one_concentrated`: by the previous lemma each class is the weak class of a member of
  `[a, a]_ρ` at an offset `l < 1`, so `l = 0`, and the member of the initial subsegment at
  offset `0` is `ρν_ρ^a` by definition.
- `initial_memberWeakClass_ne_terminal_zero`: the two subsegments have the base class, rank and
  exponent of `Δ`, with starts `start Δ` and `start Δ + q`. Since `j < q`,
  `start Δ + j ≠ start Δ + q + 0`, and `memberWeakClass_ne_of_start_add_ne` applies.
- `kpAvoidsWeakClass_initial` applies `kpAvoidsWeakClass`, with the previous lemma for the
  members of the initial subsegment (offsets below its length `q`).
- `kpWeakCuspidalSupportsDisjoint_pair_of_concentrated_right` and
  `isKPProductJacquetMultiplicityOne_of_concentrated_right` are the proofs of the lemmas without
  `_right`, with the two blocks exchanged.
- `terminal_last_concentrated`: by `IsKPSegmentSocle.mem_isKPWeakCuspidalSupport` each class is
  the weak class of a member of `[a + q, b]_ρ` at an offset `l < b - a + 1 - q = 1`, so `l = 0`.
