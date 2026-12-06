# Peeling the first or last member of a segment off a product of two segment representations

Kaplan, Lapid and Zou prove the two-segment product formulas (Proposition 7.4, printed
p. 1083) by the argument of Lapid and Mínguez, Lemma A.7, which proceeds by induction on the
lengths of the segments. For `Δ₁ = [a, b]_ρ` with `a < b` and a second segment `Δ₂`, the step
removes the beginning `ρν_ρ^a` of `Δ₁`: `Z(Δ₁)` is a subrepresentation of
`Z([a, a]_ρ) × Z([a + 1, b]_ρ)` and a quotient of `Z([a + 1, b]_ρ) × Z([a, a]_ρ)`. If
`Z([a, a]_ρ)` and `Z([a + 1, b]_ρ)` each commute irreducibly with `Z(Δ₂)`, Corollary 5.5 of
Kaplan, Lapid and Zou (p. 1070), together with a Jacquet multiplicity-one property of the pair
`(Z([a, a]_ρ), X)` for `X = Z([a + 1, b]_ρ) × Z(Δ₂)`, shows that `Z(Δ₁) × Z(Δ₂)` and
`Z(Δ₂) × Z(Δ₁)` are irreducible and isomorphic. This module states and proves that step for
the covers `(K s).pointwiseMul (determinantTwist H c)`, under the hypothesis that no member of
`Δ₂` is weakly equivalent to `ρν_ρ^a` (Definition 4.2, p. 1063); the multiplicity-one property
then follows from the support criterion. The module also proves the mirrored step, which
removes the end `ρν_ρ^b` of `Δ₁`: `Z(Δ₁)` is a subrepresentation of
`Z([a, b - 1]_ρ) × Z([b, b]_ρ)` and a quotient of `Z([b, b]_ρ) × Z([a, b - 1]_ρ)`, and the
multiplicity-one property is needed for the pair `(X, Z([b, b]_ρ))` with
`X = Z([a, b - 1]_ρ) × Z(Δ₂)`, under the hypothesis that no member of `Δ₂` is weakly equivalent
to `ρν_ρ^b`. These avoidance hypotheses are additional ones: in the final case of the proof of
Lemma A.7, Lapid and Mínguez assume only that `l(Δ₁) > 1`, that `⁻Δ₁` and `Δ₂` are unlinked, and
that the first member of `Δ₁` is neither the first member of `Δ₂` nor its predecessor; the
multiplicity there is not obtained from disjoint supports. The theorems are internal lemmas
toward Proposition 7.4, derived from the cited argument and valid under the stated hypotheses.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

## Setting

`K s` is a central `rootsOfUnity n F`-cocycle on `GL_s(F)`, the cover of `GL_s(F)` is the
extension of `(K s).pointwiseMul (determinantTwist H c)`, `D s` gives it the topology of a local
split extension, and `ε` is a faithful character of `rootsOfUnity n F`. A cuspidal segment
`Δ : KPCuspidalSegment …` (module `KPSegmentRelations`) is a segment presentation `[a, b]_ρ`
(module `KPSegment`) whose base `ρ` is irreducible and quasicuspidal and whose real number is
the reducibility exponent of `ρ`. `Δ.val.initial 1 Nat.one_pos` is the one-member initial
subsegment `[a, a]_ρ` and `Δ.val.terminal 1 hlen` the terminal subsegment `[a + 1, b]_ρ`
(module `KPSegment`); in general, for `0 < q`, `Δ.val.initial q hq` is the segment
`[a, a + q - 1]_ρ` (an initial subsegment of `[a, b]_ρ` only when `q ≤ b - a + 1`; for larger
`q` it extends `[a, b]_ρ` beyond `b`), for `q < b - a + 1`, `Δ.val.terminal q hqm` is the
terminal subsegment `[a + q, b]_ρ`, and `Δ.initial q hq`, `Δ.terminal q hqm` are the same
segments as cuspidal segments (module `KPSegmentBaseAvoidance`). The steps below use them only
with `0 < q < b - a + 1`, where both are proper subsegments and together cover `[a, b]_ρ`. `Δ.memberWeakClass i` (module `KPWeakClassScalarValues`) is the weak class
of the twist `ρν_ρ^{a+i}`. `IsKPSegmentSocle … Δ ω Z` (module `KPSegmentRepresentation`) says that
`Z` is a representation `Z(Δ)_ω` of KLZ Proposition 7.2. `IsKPInducedProduct … B hB π ω P`
(module `KPInducedProduct`) says that `P` is the normalized induction, along the block shape `B`,
of a metaplectic tensor product of the family `π` with central character `ω`.

The theorem assumes four properties of the family, each a named proposition:

- `KPProductCalculus hn hA K H c D ε` (module `KPProductExchangeStep`): induction in stages,
  induction along one block, Corollary 5.5 of Kaplan, Lapid and Zou, the skew law and radical
  of the pairing `H`, the torus formula for the twisted cocycles, and the comparison of block
  Levi cocycles with trivial cochain.
- `KPJacquetInductionSupportCriterionFor hn hA K H c D ε` (module `KPSupportMatrixDiagonal`):
  the conclusion of `KPJacquetInductionSupportCriterionStatement` for this family.
- `KPTensorFactorsFor hn hA K H c D ε` (module `KPWeakCuspidalSupportUniform`): a metaplectic
  tensor product of irreducible representations determines its factors up to weak equivalence.
- `KPSegmentSocleReversedHeadFor hn hA K H c D ε` (module `KPSegmentSplitProducts`): every
  `Z(Δ)_ω` with an irreducible quasicuspidal base and its reducibility exponent is also the
  irreducible cosocle of the decreasing product, part of KLZ Proposition 7.2.

## Declarations

- `KPProductCalculus.segmentPeelStep hcalc hcrit hfac hrev Δ₁ Δ₂ hlen hrank havoid hZ₁ hZ₂ hZI
  hZT h₂ h₂' h₃ h₃' hN hN' hW hX hW₁ hW₂ hX₁ hX₂ hP₁₂ hP₂₁`: let `Δ₁ = [a, b]_ρ` and `Δ₂` be
  cuspidal segments with `1 < b - a + 1` (`hlen`) and the same rank (`hrank`), such that no
  member of `Δ₂` has the weak class of `ρν_ρ^a` (`havoid`: for every position `l` of `Δ₂`,
  `Δ₂.memberWeakClass l ≠ Δ₁.memberWeakClass 0`). Let `Z₁ = Z(Δ₁)_{ω₁}`, `Z₂ = Z(Δ₂)_{ω₂}`,
  `ZI = Z([a, a]_ρ)_{ωI}` and `ZT = Z([a + 1, b]_ρ)_{ωT}` at any central characters. Let `W` be
  irreducible and a product both of `(ZI, Z₂)` and of `(Z₂, ZI)` at one character `ωW`, and let
  `X` be irreducible and a product both of `(ZT, Z₂)` and of `(Z₂, ZT)` at one character `ωX`;
  the degrees of `W` and `X` are given by the equations `h₂, h₂', h₃, h₃'`. If `P₁₂` and `P₂₁`
  are products of `(Z₁, Z₂)` and of `(Z₂, Z₁)` at the same character `ω`, then `P₁₂` and `P₂₁`
  are irreducible and isomorphic.
- `KPProductCalculus.segmentPeelEndStep hcalc hcrit hfac hrev Δ₁ Δ₂ hq hqm hlast hrank havoid
  hZ₁ hZ₂ hZI hZT h₂ h₂' h₃ h₃' hN hN' hW hX hW₁ hW₂ hX₁ hX₂ hP₁₂ hP₂₁`: the same with the last
  member. Here `0 < q < b - a + 1` (`hq`, `hqm`) and `b - a + 1 = q + 1` (`hlast`), so that
  `ZI = Z([a, b - 1]_ρ)_{ωI}` is a representation of `Δ₁.val.initial q hq` and
  `ZT = Z([b, b]_ρ)_{ωT}` of `Δ₁.val.terminal q hqm`. No member of `Δ₂` has the weak class of
  `ρν_ρ^b` (`havoid`: `Δ₂.memberWeakClass l ≠ (Δ₁.terminal q hqm).memberWeakClass 0`). `W` is
  irreducible and a product both of `(ZT, Z₂)` and of `(Z₂, ZT)` at `ωW`, and `X` is
  irreducible and a product both of `(ZI, Z₂)` and of `(Z₂, ZI)` at `ωX`. The conclusion is the
  same: `P₁₂` and `P₂₁` are irreducible and isomorphic.

## Proofs

`KPProductCalculus.segmentPeelStep` applies `KPProductCalculus.exchange` (module
`KPProductExchangeStep`) with `ρ := ZI`, `Y := ZT`, `π₁ := Z₁` and `π₂ := Z₂`:

- The four segment representations are irreducible (`IsKPSegmentSocle.isIrreducible`).
- `Z₁` is a subrepresentation of a product of `(ZI, ZT)` at `ω₁`
  (`KPProductCalculus.exists_initialSplit_product` with `q = 1`) and, using `hrev`, a quotient
  of a product of `(ZT, ZI)` at `ω₁` (`KPProductCalculus.exists_terminalSplit_product_of_socle`).
  The degree equation is `KPSegment.initial_degree_add_terminal_degree`.
- Every class of every weak cuspidal support of `X` is the weak class of a member of
  `[a + 1, b]_ρ` or of `Δ₂` (`KPProductCalculus.kpWeakSupportInSegmentMembers`, applied to
  `Δ₁.terminal 1 hlen` and `Δ₂` with the product `hX₁`). Since `ρν_ρ^a` is not weakly equivalent
  to a member of `[a + 1, b]_ρ`, and by `havoid` not to a member of `Δ₂`, `X` avoids the weak
  class of `ρν_ρ^a` (`KPWeakSupportInSegmentMembers.kpAvoidsWeakClass_terminal`).
- Every class of every weak cuspidal support of `ZI` is the weak class of `ρν_ρ^a`
  (`IsKPSegmentSocle.initial_one_concentrated`). With the avoidance above, the support
  criterion gives the Jacquet multiplicity-one property of the pair `(ZI, X)` at `ω`
  (`KPJacquetInductionSupportCriterionFor.isKPProductJacquetMultiplicityOne_of_concentrated`).

The remaining hypotheses of `KPProductCalculus.exchange` are `hW`, `hX`, `hW₁`, `hW₂`, `hX₁`,
`hX₂`, `hP₁₂` and `hP₂₁`.

`KPProductCalculus.segmentPeelEndStep` applies `KPProductCalculus.exchangeMirror` (module
`KPProductExchangeMirror`), the form of the exchange step in which `Z₁` embeds into a product of
`(Y, ρ)`, is a quotient of a product of `(ρ, Y)`, and the multiplicity-one property is required
for the pair `(X, ρ)`. It is applied with `ρ := ZT = Z([b, b]_ρ)`, `Y := ZI = Z([a, b - 1]_ρ)`,
`π₁ := Z₁` and `π₂ := Z₂`:

- The four segment representations are irreducible (`IsKPSegmentSocle.isIrreducible`).
- `Z₁` is a subrepresentation of a product of `(ZI, ZT)` at `ω₁`
  (`KPProductCalculus.exists_initialSplit_product` with this `q`) and, using `hrev`, a quotient
  of a product of `(ZT, ZI)` at `ω₁` (`KPProductCalculus.exists_terminalSplit_product_of_socle`).
  The degree equation is `KPSegment.initial_degree_add_terminal_degree`.
- Every class of every weak cuspidal support of `X` is the weak class of a member of
  `[a, b - 1]_ρ` or of `Δ₂` (`KPProductCalculus.kpWeakSupportInSegmentMembers`, applied to
  `Δ₁.initial q hq` and `Δ₂` with the product `hX₁`). Since `ρν_ρ^b` is not weakly equivalent to a
  member of `[a, b - 1]_ρ`, and by `havoid` not to a member of `Δ₂`, `X` avoids the weak class of
  `ρν_ρ^b` (`KPWeakSupportInSegmentMembers.kpAvoidsWeakClass_initial`).
- Every class of every weak cuspidal support of `ZT` is the weak class of `ρν_ρ^b`
  (`IsKPSegmentSocle.terminal_last_concentrated`, using `hlast`). With the avoidance above, the
  support criterion gives the Jacquet multiplicity-one property of the pair `(X, ZT)` at `ω`
  (`KPJacquetInductionSupportCriterionFor.isKPProductJacquetMultiplicityOne_of_concentrated_right`).

The remaining hypotheses of `KPProductCalculus.exchangeMirror` are `hW`, `hX`, `hW₁`, `hW₂`,
`hX₁`, `hX₂`, `hP₁₂` and `hP₂₁`.
