# Commuting segment representations

Kaplan, Lapid and Zou prove the two-segment product formulas (Proposition 7.4, printed
p. 1083) for unlinked segments by the argument of Lapid and Mínguez, Lemma A.7: by induction on
the lengths, `Z(Δ₁) × Z(Δ₂)` is irreducible and isomorphic to `Z(Δ₂) × Z(Δ₁)`. This module states
that conclusion as a proposition about two cuspidal segments, `KPSegmentsCommute`, for the covers
`(K s).pointwiseMul (determinantTwist H c)`, and restates the two induction steps of module
`KPSegmentPeelStep` in its terms: if the two pieces of `Δ₁` obtained by removing its first (or
last) member each commute with `Δ₂`, so does `Δ₁`, under the avoidance hypotheses of those steps,
which are stronger than the conditions of the final case of the proof of Lemma A.7. To feed the hypotheses of those steps, the
module shows that a product of irreducible factors exists at some central character, so that
commuting segments give an irreducible product of `Z(Δ₁)` and `Z(Δ₂)` in both orders. The
proposition and the lemmas are internal to the proof of Proposition 7.4, derived from the cited
argument. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

## Setting

`K s` is a central `rootsOfUnity n F`-cocycle on `GL_s(F)`, the cover of `GL_s(F)` is the
extension of `(K s).pointwiseMul (determinantTwist H c)`, `D s` gives it the topology of a local
split extension, and `ε` is a faithful character of `rootsOfUnity n F`. A cuspidal segment
`Δ : KPCuspidalSegment …` (module `KPSegmentRelations`) is a segment presentation `[a, b]_ρ`
(module `KPSegment`) whose base `ρ` is irreducible and quasicuspidal and whose real number is
the reducibility exponent of `ρ`. `IsKPSegmentSocle … Δ ω Z` (module `KPSegmentRepresentation`)
says that `Z` is a representation `Z(Δ)_ω` of KLZ Proposition 7.2.
`IsKPInducedProduct … B hB π ω P` (module `KPInducedProduct`) says that `P` is the normalized
induction, along the block shape `B`, of a metaplectic tensor product of the family `π` with
central character `ω`. `IsKPCommutingProduct … x y ω W` (module `KPProductExchangeMirror`) says
that `W` is irreducible and a product both of `(x, y)` and of `(y, x)` at `ω`. The family
hypotheses `KPProductCalculus`, `KPJacquetInductionSupportCriterionFor`, `KPTensorFactorsFor` and
`KPSegmentSocleReversedHeadFor` are those of module `KPSegmentPeelStep`.

## Declarations

- `KPProductCalculus.exists_character_isKPInducedProduct hcalc hr B hB hirr`: for a nonempty
  block shape `B` of `r > 0` and a family `π` of irreducible representations, some central
  character `ω` and some `P` satisfy `IsKPInducedProduct … B hB π ω P`.
- `KPProductCalculus.exists_character_pair hcalc ha hb h hx hy`: the case of two irreducible
  factors `(x, y)` along `BlockShape.ofPair a b`.
- `KPProductCalculus.exists_pair_swap hcalc ha hb h h' hx hy hP`: if a product of the
  irreducible factors `(x, y)` exists at `ω`, a product of `(y, x)` exists at the same `ω`.
- `KPSegmentsCommute hn hA K H c D ε Δ₁ Δ₂` (definition): for all central characters `ω₁`, `ω₂`
  and representations `Z₁`, `Z₂` with `IsKPSegmentSocle … Δ₁ ω₁ Z₁` and
  `IsKPSegmentSocle … Δ₂ ω₂ Z₂`, every degree `N` with `deg Δ₁ + deg Δ₂ = N` (and
  `deg Δ₂ + deg Δ₁ = N`), every central character `ω` of the cover of `GL_N(F)`, and every
  product `P₁₂` of `(Z₁, Z₂)` and `P₂₁` of `(Z₂, Z₁)` at `ω`, the representations `P₁₂` and `P₂₁`
  are irreducible and isomorphic.
- `KPSegmentsCommute.symm hcomm`: `KPSegmentsCommute … Δ₁ Δ₂` implies
  `KPSegmentsCommute … Δ₂ Δ₁`.
- `KPProductCalculus.exists_isKPCommutingProduct hcalc hcomm hZ₁ hZ₂ h h'`: if
  `KPSegmentsCommute … Δ₁ Δ₂`, then for all `Z₁ = Z(Δ₁)_{ω₁}` and `Z₂ = Z(Δ₂)_{ω₂}` there are a
  central character `ω` and a `W` with `IsKPCommutingProduct … Z₁ Z₂ ω W`.
- `KPSegmentSocleExistsFor hn hA K H c D ε` (definition): every cuspidal segment `Δ` has a
  representation `Z(Δ)_ω` at some central character `ω`.
- `KPProductCalculus.segmentsCommute_of_peel hcalc hcrit hfac hrev hex Δ₁ Δ₂ hlen hrank havoid hI
  hT`: let `Δ₁ = [a, b]_ρ` with `1 < b - a + 1` and `Δ₂` be cuspidal segments of the same rank such
  that no member of `Δ₂` has the weak class of `ρν_ρ^a` (Definition 4.2, p. 1063). If
  `[a, a]_ρ` (`Δ₁.initial 1 Nat.one_pos`) and `[a + 1, b]_ρ` (`Δ₁.terminal 1 hlen`) each commute
  with `Δ₂` in the sense of `KPSegmentsCommute`, then `Δ₁` commutes with `Δ₂`.
- `KPProductCalculus.segmentsCommute_of_peelEnd hcalc hcrit hfac hrev hex Δ₁ Δ₂ hq hqm hlast
  hrank havoid hI hT`: the same with the last member. Here `0 < q`, `b - a + 1 = q + 1`, no member
  of `Δ₂` has the weak class of `ρν_ρ^b` (the member at offset `0` of `Δ₁.terminal q hqm`), and the
  hypotheses are that `[a, b - 1]_ρ` (`Δ₁.initial q hq`) and `[b, b]_ρ` (`Δ₁.terminal q hqm`)
  each commute with `Δ₂`.
- `kpSegmentSocleExistsFor hζ H hH hn hA c hc ψ hψ D ε`: for the Kazhdan–Patterson covers
  (cocycles `steinbergKPCocycle (hc s) (ψ s) n hn hA H 0` and the Hilbert pairing `H` or its
  inverse), `KPSegmentSocleExistsFor` holds.

## Proofs

- `exists_character_isKPInducedProduct`: `KPProductCalculus.mapData` gives a comparison `m` of
  the block Levi cocycle with the cover. `exists_compatible_coveredLeviBlockPowerTensor` (module
  `KPMultisegmentCentralCharacters`) gives a central character `ω` compatible with the restricted
  tensor of the irreducible factors, `exists_isGenuineMetaplecticTensorProduct` a metaplectic
  tensor product at `ω`, and `IsKPInducedProduct.of_isGenuineMetaplecticTensorProduct` the product.
- `exists_character_pair` applies the previous lemma to `blockPairFamily`, whose members are
  irreducible by `blockPairFamily_isIrreducible`.
- `exists_pair_swap`: by `KPProductCalculus.pair_scalar`, `ω` is genuine and its value at the
  lift of `z ^ n I` is the product of the scalar power values of `x` and `y`. The product is
  commutative, so `KPProductCalculus.exists_pair` gives a product of `(y, x)` at `ω`.
- `KPSegmentsCommute.symm` exchanges the roles of the two products.
- `exists_isKPCommutingProduct`: the segment representations are irreducible
  (`IsKPSegmentSocle.isIrreducible`). Take a product `P` of `(Z₁, Z₂)` at some `ω`
  (`exists_character_pair`) and a product `P'` of `(Z₂, Z₁)` at the same `ω` (`exists_pair_swap`).
  `KPSegmentsCommute` makes `P` irreducible and isomorphic to `P'`, and
  `IsKPCommutingProduct.of_iso` gives the conclusion with `W := P`.
- `segmentsCommute_of_peel`: given `Z₁`, `Z₂`, `ω` and the products `P₁₂`, `P₂₁`, choose
  representations `ZI` of `[a, a]_ρ` and `ZT` of `[a + 1, b]_ρ` by `hex`, and irreducible products
  `W` of `ZI` and `Z₂` and `X` of `ZT` and `Z₂` in both orders by `exists_isKPCommutingProduct`
  with `hI` and `hT`. `KPProductCalculus.segmentPeelStep` then makes `P₁₂` and `P₂₁` irreducible
  and isomorphic.
- `segmentsCommute_of_peelEnd` is the same with `KPProductCalculus.segmentPeelEndStep`, where `W`
  is the product of `ZT = Z([b, b]_ρ)` and `Z₂`, and `X` that of `ZI = Z([a, b - 1]_ρ)` and `Z₂`.
- `kpSegmentSocleExistsFor`: `KPCuspidalSegment.exists_socle_head_hilbertFamily` (module
  `KPMultisegmentProductExistence`) with `kpSegmentSocleHead` (KLZ Proposition 7.2, module
  `KPSegmentSocleHeadProof`) gives representations `Z(Δ)_ω` and `L(Δ)_ω` at a common `ω`; the
  first is kept.
