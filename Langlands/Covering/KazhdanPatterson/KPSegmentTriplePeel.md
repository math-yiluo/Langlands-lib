# Peeling the first member of a segment through a three-block multiplicity condition

Module `Langlands.Covering.KazhdanPatterson.KPSegmentTriplePeel`.

## Mathematical origin

Kaplan, Lapid and Zou prove the two-segment product formulas (*Classification of irreducible
representations of metaplectic covers of the general linear group over a non-archimedean local
field*, Represent. Theory 27 (2023), Proposition 7.4, p. 1083) by the argument of Lapid and
Mínguez (Selecta Math. 2016, Appendix A, Lemma A.7), an induction on the lengths of the two
segments. For `Δ₁ = [a, b]_ρ` with `a < b` and a second segment `Δ₂`, one removes the first
member `ρν_ρ^a` of `Δ₁`: `Z(Δ₁)` is a subrepresentation of `Z([a, a]_ρ) × Z([a + 1, b]_ρ)` and a
quotient of `Z([a + 1, b]_ρ) × Z([a, a]_ρ)` (Proposition 7.2, p. 1082). Here, as in module
`KPSegment`, `ν_ρ = ν ^ s_ρ` with `ν` the absolute value of the determinant and `s_ρ` the
reducibility exponent of `ρ` (Proposition 6.10 (2)).

In the final case of the proof of Lemma A.7, Lapid and Mínguez apply their Lemma A.8 to the
**two** factors `ρν_ρ^a` and `Z([a + 1, b]_ρ) × Z(Δ₂)`. The Library's step of that form is
`KPProductCalculus.segmentPeelStep` (module `KPSegmentPeelStep`); it obtains the two-block
multiplicity from the support criterion when no member of `Δ₂` is weakly equivalent to
`ρν_ρ^a`.

This module takes a route of its own for configurations where a member of `Δ₂` other than the
first may be weakly equivalent to `ρν_ρ^a`. It checks multiplicity one at the **three-block**
shape: the metaplectic tensor product `(Z([a, a]_ρ) ⊗ Z([a + 1, b]_ρ) ⊗ Z(Δ₂))_ω` occurs once in
the Jacquet module of its normalized induction. Then the three-block form of Kaplan, Lapid and
Zou, Corollary 5.5 (p. 1070), applies. This needs an **additional hypothesis**, which is not
among the conditions of the final case of Lemma A.7: the first member of `Δ₂` is weakly
equivalent neither to `ρν_ρ^a` nor to any member of `[a + 1, b]_ρ`. Without it the three-block
multiplicity can exceed one (for instance `[0, 2]_ρ` and `[2, 2]_ρ`; see module
`KPTripleSupportMatrix`). The theorems are internal lemmas toward Proposition 7.4.

## Setting

The covers, cuspidal segments, subsegments and products are as in module `KPSegmentPeelStep`.
`K s` is a central `rootsOfUnity n F`-cocycle on `GL_s(F)`, the cover of `GL_s(F)` is the
extension of `(K s).pointwiseMul (determinantTwist H c)`, `D s` gives it the topology of a local
split extension, and `ε` is a faithful character of `rootsOfUnity n F`; `n` is positive
(`NeZero n`). For a cuspidal segment `Δ = [a, b]_ρ` (`KPCuspidalSegment`, module
`KPSegmentRelations`), `Δ.val.initial 1 Nat.one_pos` is `[a, a]_ρ`, `Δ.val.terminal 1 hlen` is
`[a + 1, b]_ρ`, and `Δ.terminal 1 hlen` is the latter as a cuspidal segment (module
`KPSegmentBaseAvoidance`). `Δ.memberWeakClass i` (module `KPWeakClassScalarValues`) is the weak
class of the member `ρν_ρ^{a+i}`, and `kpWeakClassOf … (Δ.val.member 0) _` is the weak class of
the first member itself. `IsKPSegmentSocle … Δ ω Z` (module `KPSegmentRepresentation`) says that
`Z` is a representation `Z(Δ)_ω`. `IsKPInducedProduct … B hB π ω P` (module `KPInducedProduct`)
says that `P` is the normalized induction along `B` of a metaplectic tensor product of the
family `π` with central character `ω`.

The theorems assume named properties of the family: `KPProductCalculus` (module
`KPProductExchangeStep`), `KPJacquetInductionSupportCriterionFor` (module
`KPSupportMatrixDiagonal`), `KPTensorFactorsFor` (module `KPWeakCuspidalSupportUniform`),
`KPSegmentSocleReversedHeadFor` (module `KPSegmentSplitProducts`) and `KPSegmentHeadSupportFor`
(module `KPSegmentHeadSupport`: the class of the first member of `Δ` lies in every weak cuspidal
support of the first factor of every irreducible two-block tensor subquotient of the Jacquet
modules of `Z(Δ)_ω`). Each is proved for the Kazhdan–Patterson cocycles with parameter `c` in
the module named (`kpProductCalculus`, `kpJacquetInductionSupportCriterionFor`,
`kpTensorFactorsFor_of_kp`, `kpSegmentSocleReversedHeadFor`, `kpSegmentHeadSupportFor`).

## Declarations

### `IsKPSegmentSocle.kpJacquetHeadContains`

`IsKPSegmentSocle.kpJacquetHeadContains hhead hfac Δ hZ`: under `KPSegmentHeadSupportFor` and
`KPTensorFactorsFor`, for a cuspidal segment `Δ` and `Z` with `IsKPSegmentSocle … Δ.val ω Z`,
`KPJacquetHeadContains … Z v` holds for the weak class `v` of `Δ.val.member 0`. That is, `v` lies
in every weak cuspidal support of `Z` and in every weak cuspidal support of the first factor of
every irreducible two-block tensor subquotient of every two-block normalized Jacquet module
of `Z`.

### `IsKPSegmentSocle.exists_unique_support`

Under `KPTensorFactorsFor`, for `Z` with `IsKPSegmentSocle … Δ.val ω Z` there is a multiset `S`
of weak classes such that every weak cuspidal support of `Z` equals `S`, and every element of `S`
is `Δ.memberWeakClass l` for some position `l` of `Δ`.

### `IsKPSegmentSocle.isKPWeakCuspidalSupport_initial_one`

Under `KPTensorFactorsFor`, every weak cuspidal support `T` of a representation
`Z([a, a]_ρ)_ω` (for the subsegment `Δ.val.initial 1 Nat.one_pos`) is `{Δ.memberWeakClass 0}`.

### `IsKPSegmentSocle.exists_support_terminal_one`

Under `KPTensorFactorsFor`, let `1 < length Δ` (`hlen`) and let `v` be a weak class with
`(Δ.terminal 1 hlen).memberWeakClass l ≠ v` for every position `l` (`hnot`). For `Z` with
`IsKPSegmentSocle … (Δ.val.terminal 1 hlen) ω Z`, there is a multiset `S` such that every weak
cuspidal support of `Z` equals `S`, `Δ.memberWeakClass 0 ∉ S` and `v ∉ S`.

### `KPJacquetInductionSupportCriterionFor.segmentTripleMultiplicityOne`

`hcrit.segmentTripleMultiplicityOne hhead hfac Δ₁ Δ₂ hlen hne hnot hZI hZT hZ₂ h ω`. Assume
`KPJacquetInductionSupportCriterionFor`, `KPSegmentHeadSupportFor` and `KPTensorFactorsFor`. Let
`Δ₁`, `Δ₂` be cuspidal segments with `1 < length Δ₁` (`hlen`), such that:

* `hne : Δ₁.memberWeakClass 0 ≠ Δ₂.memberWeakClass 0`;
* `hnot`: `(Δ₁.terminal 1 hlen).memberWeakClass l ≠ Δ₂.memberWeakClass 0` for every position `l`.

Let `ZI`, `ZT`, `Z₂` be representations `Z([a, a]_ρ)`, `Z([a + 1, b]_ρ)` and `Z(Δ₂)` at any central
characters, and let `h` say that their degrees sum to `N`. Then for every central character `ω`
of the cover of `GL_N(F)`,
`IsKPProductJacquetMultiplicityOne … (BlockShape.ofTriple _ _ _ _ _ _ h) _
(blockTripleFamily … ZI ZT Z₂) ω` holds: every metaplectic tensor product of `(ZI, ZT, Z₂)`
for `ω` occurs with Jordan–Hölder multiplicity one in the normalized Jacquet module, along the
same three-block shape, of its normalized induction.

### `KPProductCalculus.segmentPeelStepTriple`

`hcalc.segmentPeelStepTriple hcrit hfac hrev hhead Δ₁ Δ₂ hlen hne hnot hZ₁ hZ₂ hZI hZT h₂ h₂' h₃
h₃' hN hN' hW hX hW₁ hW₂ hX₁ hX₂ hP₁₂ hP₂₁`. Assume `KPProductCalculus`,
`KPJacquetInductionSupportCriterionFor`, `KPTensorFactorsFor`, `KPSegmentSocleReversedHeadFor`
and `KPSegmentHeadSupportFor`. Let `Δ₁ = [a, b]_ρ`, `Δ₂`, `hlen`, `hne` and `hnot` be as in the
previous statement. Let `Z₁`, `Z₂`, `ZI`, `ZT` be representations `Z(Δ₁)`, `Z(Δ₂)`,
`Z([a, a]_ρ)` and `Z([a + 1, b]_ρ)` at any central characters. Let `s₂`, `s₃`, `N` be the degree
sums of `([a, a]_ρ, Δ₂)`, `([a + 1, b]_ρ, Δ₂)` and `(Δ₁, Δ₂)`, each given in both orders. Assume:

* `W` (degree `s₂`) is irreducible and, at one central character `ωW`, is a product both of
  `(ZI, Z₂)` (`hW₁`) and of `(Z₂, ZI)` (`hW₂`);
* `X` (degree `s₃`) is irreducible and, at one central character `ωX`, is a product both of
  `(ZT, Z₂)` (`hX₁`) and of `(Z₂, ZT)` (`hX₂`);
* `P₁₂` is a product of `(Z₁, Z₂)` and `P₂₁` a product of `(Z₂, Z₁)`, both at the same central
  character `ω`.

Then `P₁₂` and `P₂₁` are irreducible and `P₁₂ ≅ P₂₁`. Unlike `KPProductCalculus.segmentPeelStep`,
no hypothesis excludes members of `Δ₂` other than the first from being weakly equivalent to
`ρν_ρ^a`, and no equality of ranks is assumed.

- `KPProductCalculus.segmentsCommute_of_peelTriple hcalc hcrit hfac hrev hhead hex Δ₁ Δ₂ hlen
  hne hnot hI hT`: the same step for `KPSegmentsCommute` (module `KPSegmentCommutation`): under
  `hne` and `hnot`, if `[a, a]_ρ` and `[a + 1, b]_ρ` commute with `Δ₂` (`hI`, `hT`), so does
  `Δ₁`; `hex` (`KPSegmentSocleExistsFor`) supplies representations `Z([a, a]_ρ)` and
  `Z([a + 1, b]_ρ)`.

## Proofs

- `IsKPSegmentSocle.kpJacquetHeadContains`: the first clause of `KPJacquetHeadContains` is
  `IsKPSegmentSocle.member_zero_mem` (module `KPSegmentHeadSupport`); the second clause is
  `KPSegmentHeadSupportFor` applied to the given cut, subquotient and tensor factorization.
- `IsKPSegmentSocle.exists_unique_support`: `S` is the multiset given by
  `IsKPSegmentSocle.isKPWeakCuspidalSupport_eq` (module `KPSegmentHeadSupport`): the image of the
  positions `l` of `Δ` under the weak class of the member `Δ.val.factors l`, which is
  `Δ.memberWeakClass l` by definition; an element of the image is the value at some position.
- `IsKPSegmentSocle.isKPWeakCuspidalSupport_initial_one`: a multiset equals `{x}` when it has one
  element and all its elements are `x`. The cardinality is that of the positions of the
  one-member segment, by `IsKPSegmentSocle.isKPWeakCuspidalSupport_eq`, and the elements are
  `Δ.memberWeakClass 0` by `IsKPSegmentSocle.initial_one_concentrated` (module
  `KPSegmentBaseAvoidance`).
- `IsKPSegmentSocle.exists_support_terminal_one`: take `S` from
  `IsKPSegmentSocle.exists_unique_support` for `Δ.terminal 1 hlen`. If `Δ.memberWeakClass 0`
  were in `S`, it would be the class of a member of `[a + 1, b]_ρ`, contradicting
  `KPCuspidalSegment.terminal_memberWeakClass_ne_zero` (module `KPSegmentBaseAvoidance`). If `v`
  were in `S`, this would contradict `hnot`.
- `KPJacquetInductionSupportCriterionFor.segmentTripleMultiplicityOne`: apply
  `KPJacquetInductionSupportCriterionFor.tripleMultiplicityOne` (module `KPTripleSupportMatrix`)
  with `x = ZI`, `y = ZT`, `z = Z₂`, `u = Δ₁.memberWeakClass 0`, `v = Δ₂.memberWeakClass 0` and
  `S` from `IsKPSegmentSocle.exists_support_terminal_one`. Irreducibility of the three factors
  is `IsKPSegmentSocle.isIrreducible`. The support of `x` is
  `IsKPSegmentSocle.isKPWeakCuspidalSupport_initial_one`, and the head condition on `z` is
  `IsKPSegmentSocle.kpJacquetHeadContains` for `Δ₂`.
- `KPProductCalculus.segmentPeelStepTriple`: `hcalc.exists_initialSplit_product` gives a product
  of `(ZI, ZT)` containing `Z₁` as a subrepresentation, and
  `hcalc.exists_terminalSplit_product_of_socle hrev` gives a product of `(ZT, ZI)` with `Z₁` as a
  quotient (module `KPSegmentSplitProducts`). The degrees of `[a, a]_ρ` and `[a + 1, b]_ρ` add up
  to that of `Δ₁` (`initial_degree_add_terminal_degree`). The three-block multiplicity one is
  `segmentTripleMultiplicityOne`. With these, `KPProductCalculus.exchangeTriple` (module
  `KPProductTripleExchange`) gives the conclusion.
- `KPProductCalculus.segmentsCommute_of_peelTriple`: `hex` gives `Z([a, a]_ρ)` and
  `Z([a + 1, b]_ρ)`, `KPProductCalculus.exists_isKPCommutingProduct` turns `hI` and `hT` into
  irreducible products `W` and `X` in both orders, and `segmentPeelStepTriple` concludes.
