# Weakly equal segments

Module `Langlands.Covering.KazhdanPatterson.KPSegmentEqualCommutation`.

## Mathematical origin

Kaplan, Lapid and Zou prove the two-segment product formulas (Proposition 7.4 of *Classification
of irreducible representations of metaplectic covers of the general linear group over a
non-archimedean local field*, Represent. Theory 27 (2023), p. 1083) for segments that are not
linked by the argument of Lapid and Mínguez, Lemma A.7 (Selecta Math. 2016, Appendix A), an
induction on the sum of the lengths. The first case in the proof of Lemma A.7 is that of two equal
segments `Δ₁ = Δ₂ = [a, b]_ρ` with `a < b`: with `b(Δᵢ)` the first member `ρν^a` and `⁻Δᵢ` the
segment `[a + 1, b]_ρ`, `Z(Δ₁) × Z(Δ₂)` embeds in `b(Δ₁) × b(Δ₂) × Z(⁻Δ₁) × Z(⁻Δ₂)` and is a
quotient of `Z(⁻Δ₁) × Z(⁻Δ₂) × b(Δ₁) × b(Δ₂)`. The products `b(Δ₁) × b(Δ₂)` and
`Z(⁻Δ₁) × Z(⁻Δ₂)` are irreducible by the induction hypothesis, and Lemma A.8 of Lapid and Mínguez
gives irreducibility. For the covers, the segments are only weakly equal (their lines agree up to
a shift, with equal starts and lengths), and Corollary 5.5 of Kaplan, Lapid and Zou (p. 1070)
takes the place of Lemma A.8. The theorems here are internal to the proof of Proposition 7.4,
derived from the cited argument; together with the module `KPSegmentUnlinkedInduction` they show
that segments of the same rank that are not weakly linked commute, given only the one-member base
cases `KPSegmentSingletonBaseStatement`. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

## Setting

`K s` is a central `rootsOfUnity n F`-cocycle on `GL_s(F)`, the cover of `GL_s(F)` is the
extension of `(K s).pointwiseMul (determinantTwist H c)`, `D s` gives it the topology of a local
split extension, and `ε` is a faithful character of `rootsOfUnity n F`. All representations are
genuine smooth representations (`KPGenuineSmoothRep`) of these covers.

A product of `(x, y)` at a central character `ω` is an `IsKPInducedProduct` for the two-block
shape `BlockShape.ofPair` and the family `blockPairFamily … x y`. `IsKPCommutingProduct … x y ω W`
(module `KPProductExchangeMirror`) says that `W` is irreducible and a product of `(x, y)` and of
`(y, x)`, both at `ω`. `IsKPProductJacquetMultiplicityOne` is the multiplicity-one hypothesis of
Corollary 5.5 for a pair of irreducible representations.

A cuspidal segment `Δ : KPCuspidalSegment …` (module `KPSegmentRelations`) is a segment `[a, b]_ρ`
with irreducible quasicuspidal base `ρ` and the reducibility exponent of `ρ`; `Δ.val.start` is `a`,
`Δ.val.length` is `b - a + 1` and `Δ.val.rank` is the rank of `ρ`. `Δ.weakClassAt x` (module
`KPSegmentSeparatedCommutation`) is the weak class (Definition 4.2, p. 1063) of `ρν_ρ^x`, and
`Δ.memberWeakClass i` (module `KPWeakClassScalarValues`) that of the member `ρν_ρ^{a+i}`.
`Δ.initial 1` and `Δ.terminal 1` (module `KPSegmentBaseAvoidance`) are `[a, a]_ρ` and
`[a + 1, b]_ρ`. `KPSegmentsCommute … Δ₁ Δ₂` (module `KPSegmentCommutation`) says that products of
`Z(Δ₁)` and `Z(Δ₂)` in either order at the same central character are irreducible and isomorphic.
`KPNestedCommuteBelow … m` (module `KPSegmentUnlinkedInduction`) says that `Δ₁` and `Δ₂` commute
whenever they have the same rank, `Δ₂` is weakly contained in `Δ₁` and the total length is less
than `m`.

The family hypotheses `hcalc` (`KPProductCalculus`, module `KPProductExchangeStep`), `hcrit`
(`KPJacquetInductionSupportCriterionFor`), `hfac` (`KPTensorFactorsFor`), `hrev`
(`KPSegmentSocleReversedHeadFor`, module `KPSegmentSplitProducts`), `hex`
(`KPSegmentSocleExistsFor`, module `KPSegmentCommutation`) and `hcomm`
(`KPIrreducibleProductCommutationFor`, module `KPSegmentSingletonCommutation`) are, for the
Kazhdan–Patterson covers of parameter `c` (the family of `KPTwoSegmentProductStatement`: for each
`s`, the cover of `GL_s(F)` is the extension of
`(steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c)` with `H` the
Hilbert norm residue pairing or its inverse), supplied by `kpProductCalculus`,
`kpJacquetInductionSupportCriterionFor`, `kpTensorFactorsFor_of_kp`,
`kpSegmentSocleReversedHeadFor`, `kpSegmentSocleExistsFor` and
`kpIrreducibleProductCommutationFor`.

## Declarations

- `KPProductCalculus.isIrreducible_of_doublePeel hcalc …`: let `ρ₁, Y₁, π₁, ρ₂, Y₂, π₂` be
  irreducible of ranks `p₁, q₁, s₁, p₂, q₂, s₂` with `pᵢ + qᵢ = sᵢ`. For `i = 1, 2` let `πᵢ` be
  a subrepresentation of a product of `(ρᵢ, Yᵢ)` and a quotient of a product of `(Yᵢ, ρᵢ)` (at any
  central characters). Let `Y`, `V`, `W₁`, `W₂` satisfy `IsKPCommutingProduct` for the pairs
  `(π₁, ρ₂)`, `(π₁, Y₂)`, `(ρ₁, ρ₂)` and `(Y₁, Y₂)`, each at some central character. Let `P₁₂` be
  a product of `(π₁, π₂)` at `ω`, and let the pair `(W₁, W₂)` satisfy
  `IsKPProductJacquetMultiplicityOne` at `ω`. Then `P₁₂` is irreducible. The ranks are passed as
  natural-number equations in both orders.
- `KPCuspidalSegment.memberWeakClass_initial_one Δ l hl`: the member of `[a, a]_ρ` (`l < 1`) has
  the weak class `Δ.weakClassAt a`.
- `KPCuspidalSegment.memberWeakClass_terminal_one Δ hlen l`: for `Δ` with at least two members,
  the member at offset `l` of `[a + 1, b]_ρ` has the weak class `Δ.weakClassAt (a + 1 + l)`.
- `KPProductCalculus.segmentsCommute_of_equal hcalc hcrit hfac hrev hex hcomm ih Δ₁ Δ₂ k hm hrank hk
  hs hl h2`: let `Δ₁ = [a, b]_ρ` and `Δ₂ = [c, d]_{ρ'}` have the same rank (`hrank`), let the line
  of `Δ₂` be the line of `Δ₁` shifted by `k` (`hk`: `Δ₂.weakClassAt y = Δ₁.weakClassAt (y + k)`
  for every `y`), with `c + k = a` (`hs`), equal lengths (`hl`) and at least two members (`h2`).
  If `KPNestedCommuteBelow … m` holds (`ih`) and the total length is at most `m` (`hm`), then
  `KPSegmentsCommute … Δ₁ Δ₂`.
- `kpSegmentsCommute_of_equal hζ H hH hn hA c hc ψ hψ D ε m ih Δ₁ Δ₂ k hm hrank hk hs hl h2`: the
  same statement for the Kazhdan–Patterson covers, with every faithful character `ε`. It is the
  hypothesis `hequal` of `kpNestedCommuteBelow` and `kpSegmentsCommute_of_not_isWeaklyLinked_of_base`.
- `kpSegmentsCommute_of_not_isWeaklyLinked_of_singletonBase hζ H hH hn hA c hc ψ hψ D hbase ε Δ₁ Δ₂
  hrank h`: for the Kazhdan–Patterson covers, assume `KPSegmentSingletonBaseStatement` (`hbase`).
  Then cuspidal segments `Δ₁` and `Δ₂` of the same rank that are not weakly linked
  (`¬ Δ₁.IsWeaklyLinked Δ₂`, module `KPSegmentUnlinkedCases`) satisfy `KPSegmentsCommute … Δ₁ Δ₂`.

## Proofs

- `isIrreducible_of_doublePeel`: products of each needed pair and triple exist at the central
  characters determined by `ω` (`KPProductCalculus.exists_pair`, `.exists_triple`), and induction
  in stages (`hcalc.assoc.leftTriple`, `.rightTriple`) identifies them. The subrepresentation
  chain is `π₁ × π₂ ⊆ π₁ × ρ₂ × Y₂ ≅ Y × Y₂ ≅ ρ₂ × π₁ × Y₂ ≅ ρ₂ × V`, `V ⊆ ρ₁ × Y₁ × Y₂ ≅ ρ₁ × W₂`,
  so `ρ₂ × V ⊆ ρ₂ × ρ₁ × W₂ ≅ W₁ × W₂`; the quotient chain is `π₁ × Y₂ × ρ₂ ↠ π₁ × π₂` with
  `π₁ × Y₂ × ρ₂ ≅ V × ρ₂`, and `Y₂ × Y₁ × ρ₁ ↠ V` with `Y₂ × Y₁ × ρ₁ ≅ W₂ × ρ₁`, so
  `W₂ × ρ₁ × ρ₂ ↠ V × ρ₂` and `W₂ × ρ₁ × ρ₂ ≅ W₂ × W₁`. Two private lemmas compose the
  subrepresentation and quotient relations. Hence `P₁₂` is a subrepresentation of a product of
  `(W₁, W₂)` and a quotient of a product of `(W₂, W₁)` at `ω`, and `hcalc.criterion.pair`
  (Corollary 5.5) with the multiplicity-one hypothesis gives irreducibility.
- `memberWeakClass_initial_one`, `memberWeakClass_terminal_one`: from
  `KPCuspidalSegment.memberWeakClass_eq_weakClassAt` and `weakClassAt_initial`,
  `weakClassAt_terminal`.
- `segmentsCommute_of_equal`: the pairs `([a, a]_ρ, [c, c]_{ρ'})`, `([a + 1, b]_ρ, [c + 1, d]_{ρ'})`,
  `(Δ₁, [c, c]_{ρ'})` and `(Δ₁, [c + 1, d]_{ρ'})` are weakly nested with the offset `k` and of
  smaller total length, so they commute by `ih`, and `KPProductCalculus.exists_isKPCommutingProduct`
  produces `W₁`, `W₂`, `Y`, `V`. `Z(Δᵢ)` is a subrepresentation of a product of
  `(b(Δᵢ), Z(⁻Δᵢ))` (`KPProductCalculus.exists_initialSplit_product`) and a quotient of a product
  of `(Z(⁻Δᵢ), b(Δᵢ))` (`exists_terminalSplit_product_of_socle`, using `hrev`). By
  `KPProductCalculus.kpWeakSupportInSegmentMembers`, every class of a weak cuspidal support of `W₁`
  is the class of `ρν^a` (for `Δ₂`, through `hk` and `hs`), and every class of a weak cuspidal
  support of `W₂` is the class of `ρν^x` with `a + 1 ≤ x ≤ b`, hence differs from that of `ρν^a`
  by `KPCuspidalSegment.weakClassAt_injective`. So
  `KPJacquetInductionSupportCriterionFor.isKPProductJacquetMultiplicityOne_of_concentrated` gives
  the multiplicity-one hypothesis, and `isIrreducible_of_doublePeel` shows that a product of
  `(Z(Δ₁), Z(Δ₂))` is irreducible. `hcomm` gives the isomorphism with a product in the other
  order, which is therefore irreducible too.
- `kpSegmentsCommute_of_equal`: `segmentsCommute_of_equal` with the family hypotheses supplied as
  described in the setting.
- `kpSegmentsCommute_of_not_isWeaklyLinked_of_singletonBase`:
  `kpSegmentsCommute_of_not_isWeaklyLinked_of_base` with `hequal` given by
  `kpSegmentsCommute_of_equal`.
