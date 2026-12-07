# Commutation of separated segments of length one

Kaplan, Lapid and Zou prove the two-segment product formulas (Proposition 7.4, printed
p. 1083) for unlinked segments by the argument of Lapid and Mínguez, Lemma A.7, an induction on
the lengths of the two segments whose base case concerns two quasicuspidal representations. The
module `KPSegmentSeparatedCommutation` carries out the induction for separated segments with the
case of length one as a hypothesis. This module proves that case from two inputs:

- part (1) of Kaplan, Lapid and Zou, Proposition 6.10 (printed p. 1081): a product of two
  irreducible quasicuspidal genuine representations is irreducible unless the second is weakly
  equivalent to a real twist of the first;
- irreducible products commute: an irreducible product is isomorphic to the product of the same
  factors in the reversed order (a consequence of the Jordan–Hölder comparison of
  Proposition 5.2(5), printed p. 1069).

It then removes the hypothesis from the induction. For the Kazhdan–Patterson covers both inputs
are theorems of the Library: `kpTwoCuspidalProduct` proves `KPTwoCuspidalProductStatement` and
`kpIrreducibleProductCommutation` proves `KPIrreducibleProductCommutationStatement`; the last
section restates them for one family of cocycles. The definitions and the theorems about
segments are internal to the proof of Proposition 7.4, derived from the cited argument.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

## Setting

`K s` is a central `rootsOfUnity n F`-cocycle on `GL_s(F)`, the cover of `GL_s(F)` is the
extension of `(K s).pointwiseMul (determinantTwist H c)`, `D s` gives it the topology of a local
split extension, and `ε` is a faithful character of `rootsOfUnity n F`. `𝓡 s` denotes the genuine
smooth representations of this cover and `𝒯[s] t` the real twist `π ↦ π ν ^ t`
(`kpRealPowerTwist`). `IsKPInducedProduct … B hB σ ω P` (module `KPInducedProduct`) says that `P`
is isomorphic to the normalized parabolic induction of a metaplectic tensor product of the
family `σ` along the block shape `B` with central character `ω`; `blockPairFamily … x y` is the
family `(x, y)` along `BlockShape.ofPair a b ha hb h`. `kpWeakClassOf … π hπ` (module
`KPWeakCuspidalSupport`) is the weak class of an irreducible genuine representation `π`, tagged by
its rank; weak equivalence is Definition 4.2 (printed p. 1063). A cuspidal segment
`Δ : KPCuspidalSegment …` (module `KPSegmentRelations`) is a segment `[a, b]_ρ` whose base `ρ` is
irreducible and quasicuspidal with reducibility exponent `s` (`ν_ρ = ν ^ s`); its members are
`ρν_ρ^{a+i}`. `IsKPSegmentSocle … Δ ω Z` says that `Z` is `Z(Δ)_ω`, the irreducible socle of a
product of the members of `Δ` at the central character `ω`. `KPCuspidalSegment.weakClassAt`,
`KPCuspidalSegment.IsSeparatedFrom` and `KPCuspidalSegment.AreSeparated` are defined in
`KPSegmentSeparatedCommutation`; `KPSegmentsCommute … Δ₁ Δ₂` (module `KPSegmentCommutation`) says
that products of `Z(Δ₁)` and `Z(Δ₂)` in either order at the same central character are
irreducible and isomorphic. The family hypotheses `hcalc`, `hcrit`, `hfac`, `hrev` and `hex` are
those of `KPProductCalculus.segmentsCommute_of_areSeparated`.

## Declarations

Weak classes and transport:

- `kpGenuine_isIrreducible_of_iso e h`: irreducibility passes along an isomorphism of genuine
  representations.
- `kpWeakClassOf_eq_iff hx hy`: two irreducible representations of the same cover have the same
  weak class if and only if they are weakly equivalent.
- `kpWeakClassOf_rank_eq h`: representations with the same weak class live on covers of the same
  rank.
- `kpWeakClassOf_eq_of_iso hx hy e`: isomorphic irreducible representations have the same weak
  class.
- `kpWeakClassOf_realPowerTwist_congr h t hxt hyt`: if `x` and `y` have the same weak class, so do
  `x ν ^ t` and `y ν ^ t`.
- `kpGenuine_isIrreducible_of_isKPWeaklyEquivalent h hx`: a representation weakly equivalent to an
  irreducible one is irreducible.
- `kpWeakClassOf_rankCastRep`, `isKPQuasicuspidal_rankCastRep`,
  `isKPReducibilityExponent_rankCastRep`: transport `rankCastRep … h` along an equality of ranks
  `h : s = t` keeps the weak class, quasicuspidality and reducibility exponents.
- `heq_const_of_eq_oneBlock hd hS α π h`: a family along a block shape `S` equal to
  `oneBlock d hd` whose entries are all heterogeneously equal to `π` is heterogeneously equal to
  the constant family `(π)`.

The two inputs, for one family of cocycles:

- `KPCuspidalPairCriterionFor hn hA K H c D ε` (definition): for irreducible quasicuspidal
  `x ∈ 𝓡 a`, `y ∈ 𝓡 b` and every `P` with `IsKPInducedProduct … (BlockShape.ofPair a b …) …
  (x, y) ω P`, either `P` is irreducible or there are a real `s` and a proof that `x ν ^ s` is
  irreducible such that `x ν ^ s` and `y` have the same weak class.
- `KPTwoCuspidalProductFor hn hA K H c D ε` (definition): the first two conjuncts of
  `KPTwoCuspidalProductStatement` for these covers, written with `IsGenuineMetaplecticTensorProduct`
  and `kpNormalizedInduction` along `Shahidi.twoBlocks r₁ r₂ h₁ h₂`: for irreducible quasicuspidal
  `ρ₁ ∈ 𝓡 r₁`, `ρ₂ ∈ 𝓡 r₂` and every metaplectic tensor product `τ` of `(ρ₁, ρ₂)` with any map
  data `m` and central character `ω`, the induced representation of `τ` is irreducible if
  `r₁ ≠ r₂`; if `r₁ = r₂ = r`, it is irreducible or `ρ₁ ν ^ s` is weakly equivalent to `ρ₂` for
  some real `s`.
- `KPTwoCuspidalProductFor.pairCriterion hT`: `KPTwoCuspidalProductFor` implies
  `KPCuspidalPairCriterionFor`.
- `KPCuspidalPairCriterionFor.eq_twist_of_not_isIrreducible hpair ha hb h hx hy qx qy hs₀ hP hred
  hxp hxm`: if `s₀` is the reducibility exponent of `x` (`IsKPReducibilityExponent`) and the
  product `P` of `(x, y)` is reducible, then `y` has the weak class of `x ν ^ s₀` or of
  `x ν ^ (-s₀)`.
- `KPIrreducibleProductCommutationFor hn hA K H c D ε` (definition): the conclusion of
  `KPIrreducibleProductCommutationStatement` for these covers: for a block shape `B` with
  `0 < B.length`, irreducible factors `π i`, metaplectic tensor products `τ` of `π` along `B` and
  `τ'` of `(π i.rev)` along `B.reverse` with the same central character `ω`, if the induced
  representation of `τ` is irreducible, it is isomorphic to the induced representation of `τ'`.
- `KPIrreducibleProductCommutationFor.pair hcomm ha hb h h' hx hy hP hQ hirr`: for irreducible `x`,
  `y`, a product `P` of `(x, y)` and a product `Q` of `(y, x)` at the same central character, if
  `P` is irreducible then `P ≅ Q`.

Segments of length one:

- `KPProductCalculus.isKPWeaklyEquivalent_of_oneBlock hcalc hd hπ hP`: a product `P` of the
  one-term family `(π)` along `oneBlock d hd`, at any central character, is weakly equivalent to
  the irreducible `π`.
- `KPProductCalculus.isKPWeaklyEquivalent_of_oneBlock_socle hcalc hd hπ hP hsoc`: an irreducible
  socle `Z` of such a product is weakly equivalent to `π`.
- `KPCuspidalSegment.rank_eq_degree_of_length_eq_one Δ h`: a segment with one position has degree
  equal to its rank.
- `KPProductCalculus.isKPWeaklyEquivalent_of_segmentSocle_of_length_eq_one hcalc Δ h hZ`: for
  `Δ = [a, a]_ρ` and `Z = Z(Δ)_ω`, the member `ρν_ρ^a`, transported to the rank `deg Δ` by
  `rankCastRep`, is weakly equivalent to `Z`.
- `KPCuspidalSegment.kpWeakClassOf_twist_member_zero Δ k ht hirr`: for `t = s k`, the twist
  `(ρν_ρ^a) ν ^ t` of the first member of `Δ = [a, b]_ρ` has the weak class
  `Δ.weakClassAt (a + k)`.
- `KPProductCalculus.isIrreducible_of_ne_adjacent_of_length_eq_one hcalc hpair h₁ h₂ hadj hZ₁ hZ₂
  h hP`: let `Δ₁ = [a₁, a₁]_{ρ₁}` and `Δ₂ = [a₂, a₂]_{ρ₂}` have one position each, such that
  `Δ₂.weakClassAt a₂` is neither `Δ₁.weakClassAt (a₁ + 1)` nor `Δ₁.weakClassAt (a₁ - 1)` (`hadj`),
  let `Z₁ = Z(Δ₁)_{ω₁}`, `Z₂ = Z(Δ₂)_{ω₂}`, and let `P` be a product of `(Z₁, Z₂)` at any central
  character; then `P` is irreducible.
- `KPProductCalculus.isIrreducible_of_isSeparatedFrom_of_length_eq_one hcalc hpair h₁ h₂ hsep hZ₁
  hZ₂ h hP`: the same conclusion for one-member segments with `Δ₁.IsSeparatedFrom Δ₂` in place
  of `hadj`.
- `KPProductCalculus.segmentsCommute_of_length_eq_one hcalc hpair hcomm h₁ h₂ hsep`: separated
  cuspidal segments `Δ₁`, `Δ₂` with one position each commute: `KPSegmentsCommute … Δ₁ Δ₂`. This is
  the hypothesis `hbase` of `KPProductCalculus.segmentsCommute_of_areSeparated`.
- `KPProductCalculus.segmentsCommute_of_ne_adjacent_of_length_eq_one hcalc hpair hcomm h₁ h₂ hadj₁
  hadj₂`: cuspidal segments `Δ₁`, `Δ₂` with one position each commute when the condition `hadj` of
  `isIrreducible_of_ne_adjacent_of_length_eq_one` holds in both directions. This covers in
  particular two one-member segments whose members have the same weak class.
- `KPProductCalculus.segmentsCommute_of_areSeparated_of_pairCriterion hcalc hcrit hfac hrev hex
  hpair hcomm Δ₁ Δ₂ hrank hsep`: separated cuspidal segments of the same rank
  (`hrank : Δ₂.val.rank = Δ₁.val.rank`) commute.

For the Kazhdan–Patterson covers (`K s = steinbergKPCocycle (hc s) (ψ s) n hn hA H 0`):

- `kpIrreducibleProductCommutationFor`: `KPIrreducibleProductCommutationFor` holds, by
  `kpIrreducibleProductCommutation`.
- `kpTwoCuspidalProductFor`: `KPTwoCuspidalProductFor` holds, by the first two conjuncts of
  `kpTwoCuspidalProduct`.
- `kpCuspidalPairCriterionFor`: `KPCuspidalPairCriterionFor` holds.

## Proofs

- The weak-class lemmas unfold `kpWeakClassOf` as the pair of the rank and the quotient class of
  the representation (`Sigma.mk`, `Quotient.sound`, `Quotient.exact`); the twist lemma uses
  `IsKPWeaklyEquivalent.realPowerTwist`. Weak equivalence preserves irreducibility because a
  twist by a character of the determinant does (`SmoothRep.isIrreducible_twist_iff`). The
  transport lemmas substitute the equality of ranks.
- `pairCriterion` unpacks the product into map data `m`, a metaplectic tensor product `τ` and an
  isomorphism `e`, and splits on `a = b`: on equal ranks it applies the second conjunct and
  converts weak equivalence into equality of weak classes; on different ranks the first conjunct
  gives irreducibility. In both cases irreducibility moves to `P` along `e`.
- `eq_twist_of_not_isIrreducible` applies the criterion; the reducible case gives `s` with
  `x ν ^ s` weakly equivalent to `y` on the same rank. Replacing `y` by `x ν ^ s` in the tensor
  product (`IsGenuineMetaplecticTensorProduct.of_block_weakEquivalences`), the defining property
  of the reducibility exponent `s₀` forces `s = s₀` or `s = -s₀`.
- `KPIrreducibleProductCommutationFor.pair` rewrites the product of `(y, x)` along the reversed
  pair shape (`BlockShape.ofPair_reverse`, `blockPairFamily_rev_heq`) and applies the
  commutation to the tensor products of the two products.
- `isKPWeaklyEquivalent_of_oneBlock`: the one-block product of `π` at the central character of
  `π` (`exists_centralCharacter_of_irreducible_genuine`) is isomorphic to `π`
  (`KPOneBlockProductFor.isKPInducedProduct_self` from `hcalc.oneBlockProduct`), and products of
  weakly equivalent families are weakly equivalent
  (`kpInduced_weaklyEquivalent_of_weakBlockEquivalence`), whatever the central characters.
  `isKPWeaklyEquivalent_of_oneBlock_socle` adds that the product is irreducible, so its
  irreducible socle is isomorphic to it (`IsIrreducibleSocle.nonempty_equiv_of_subrepresentation`).
- `isKPWeaklyEquivalent_of_segmentSocle_of_length_eq_one`: the shape of `Δ` equals
  `oneBlock (deg Δ)` (`BlockShape.ext_of_size`) and its family of members is the constant family
  of the transported first member (`heq_const_of_eq_oneBlock`), so the product defining
  `Z(Δ)_ω` is a one-block product and the previous lemma applies.
- `kpWeakClassOf_twist_member_zero` combines the two real twists into one
  (`kpRealPowerTwistAddIso`) and compares exponents with `ring`.
- `isIrreducible_of_ne_adjacent_of_length_eq_one` argues by contradiction. Replacing `Z₁`, `Z₂`
  by the weakly equivalent transported members `ρ₁ν_{ρ₁}^{a₁}`, `ρ₂ν_{ρ₂}^{a₂}` keeps `P` a
  product of the two factors. These are irreducible and quasicuspidal, and the first has
  reducibility exponent `s₁` (`IsKPReducibilityExponent.realPowerTwist`). By
  `eq_twist_of_not_isIrreducible`, the weak class of the second, `Δ₂.weakClassAt a₂`, equals that
  of `ρ₁ν_{ρ₁}^{a₁} ν ^ {±s₁}`, which is `Δ₁.weakClassAt (a₁ ± 1)`; `hadj` excludes both.
- `isIrreducible_of_isSeparatedFrom_of_length_eq_one` obtains `hadj` from separation at the
  coordinates `a₁ ± 1`, which lie in `[a₁ - 1, a₁ + 1]`.
- `segmentsCommute_of_ne_adjacent_of_length_eq_one` and `segmentsCommute_of_length_eq_one` apply
  the corresponding irreducibility lemma in both orders (the hypothesis is assumed both ways) and
  `KPIrreducibleProductCommutationFor.pair` for the isomorphism.
- `segmentsCommute_of_areSeparated_of_pairCriterion` supplies
  `segmentsCommute_of_length_eq_one` as the hypothesis `hbase` of
  `segmentsCommute_of_areSeparated`.
- The family theorems apply `kpIrreducibleProductCommutation` and `kpTwoCuspidalProduct` with the
  family's parameters.
