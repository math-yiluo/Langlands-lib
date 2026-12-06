# Segment representations inside products of their subsegment representations, at the same character

Let `Δ = [a, b]_ρ` be a segment (`KPSegment`) for the covers
`(K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)`, with an irreducible quasicuspidal
base, and let `0 < q < b - a + 1`. Write `Δ.initial q = [a, a + q - 1]_ρ` and
`Δ.terminal q = [a + q, b]_ρ`. Kaplan, Lapid and Zou, §7.1 (Proposition 7.2), define `Z(Δ)_ω` as
the socle of the increasing product `(ρν_ρ^a × ⋯ × ρν_ρ^b)_ω`; in the Library this is
`IsKPSegmentSocle`. The proof of their Proposition 7.4 (printed p. 1083), following Lapid and
Mínguez, Lemma A.7, uses that `Z(Δ)` is a subrepresentation of
`Z([a, a + q - 1]_ρ) × Z([a + q, b]_ρ)` and a quotient of
`Z([a + q, b]_ρ) × Z([a, a + q - 1]_ρ)`.

The Library modules `KPSegmentEmbedding` and `KPSegmentReversedEmbedding` prove these relations
for any given metaplectic tensor product of the two subsegment representations at the character
`ω` of `Z(Δ)_ω`. This module shows that such products exist: a product at `ω` exists when `ω` is
genuine and its value at the lift of `a ^ n I` is the product of the scalars of the factors
(`KPProductCalculus.exists_pair`), and the scalar of `Z(Δ)` is the product of the scalars of the
members of `Δ`, which splits along the two subsegments. The statements are internal lemmas
derived from the cited definitions. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

## Setting

`K s` is a central `rootsOfUnity n F`-cocycle on `GL_s(F)`, the cover is the extension of
`(K s).pointwiseMul (determinantTwist H c)`, `D s` gives it the topology of a local split
extension, and `ε` is a faithful character of `rootsOfUnity n F`. `hn : (n : F) ≠ 0` and
`hA : ∀ a : rootsOfUnity n F, a ^ n = 1`.

- `KPProductCalculus hn hA K H c D ε` (module `KPProductExchangeStep`) bundles induction in
  stages (`assoc : KPProductAssociativityFor …`), the one-block statement, Corollary 5.5 of
  Kaplan, Lapid and Zou, skewness and the radical of `H`, the torus formula for the covers, and
  comparisons with trivial cochain for every block shape.
- `IsKPInducedProduct … B hB π ω P` (module `KPInducedProduct`): `P` is isomorphic to the
  normalized induction of a metaplectic tensor product of the family `π` at `ω` along the block
  shape `B`.
- `kpScalarPowerValue X a` and `kpBlockScalar B π a i` (module
  `KPMultisegmentCoarseCompatibility`): the scalar by which the lift of `a ^ n I` acts on `X`,
  and this value for the factor `π i`.
- `IsKPSegmentReversedHead … Δ ω Z` (module `KPSegmentReversedEmbedding`): `Z` is the
  irreducible cosocle of a decreasing product `(ρν_ρ^b × ⋯ × ρν_ρ^a)_ω`.

## Declarations

- `KPSegmentSocleReversedHeadFor hn hA K H c D ε` (definition): every `Z(Δ)_ω`
  (`IsKPSegmentSocle`) of a segment `Δ` whose base is irreducible and quasicuspidal and whose
  real number `s` is the reducibility exponent of the base (`IsKPReducibilityExponent`) satisfies
  `IsKPSegmentReversedHead`. For the Kazhdan–Patterson covers this is part of Kaplan, Lapid and
  Zou, Proposition 7.2: `Z(Δ)_ω` is also the irreducible cosocle of the decreasing product.
- `KPSegment.prod_kpBlockScalar_initial_terminal Δ q hq hqm a`: the product over the members of
  `Δ` of their block scalars at `a` is the product of the corresponding products for
  `Δ.initial q hq` and `Δ.terminal q hqm`.
- `KPProductCalculus.segmentSocle_scalar hcalc Δ hb hZ`: for `Z(Δ)_ω` with an irreducible base,
  `ω` is genuine (`ω (inl a) = ε a` for `n`-th roots of unity `a`), and at the lift of `a ^ n I`
  it takes the product of the block scalars of the members.
- `KPProductCalculus.kpScalarPowerValue_segmentSocle hcalc Δ hb hZ a`: the scalar of `Z(Δ)_ω`
  at `a` is that product.
- `IsKPSegmentSocle.isIrreducible hZ`: a representation `Z(Δ)_ω` is irreducible.
- `KPProductCalculus.exists_initialSplit_product hcalc Δ hb hqc q hq hqm hZ hZI hZT`: for
  `Z(Δ)_ω`, `Z([a, a + q - 1]_ρ)_{ωI}` and `Z([a + q, b]_ρ)_{ωT}` (any `ωI`, `ωT`), there is a
  product `I` of `(Z([a, a + q - 1]_ρ), Z([a + q, b]_ρ))` along
  `BlockShape.ofPair (deg Δ.initial q) (deg Δ.terminal q)` at `ω` with `Z(Δ)_ω ⊂ I`.
- `KPProductCalculus.exists_terminalSplit_product hcalc Δ hb hqc q hq hqm hZ hZI hZT hZr hZIr
  hZTr`: if moreover the three representations satisfy `IsKPSegmentReversedHead`, there is a
  product `I` of `(Z([a + q, b]_ρ), Z([a, a + q - 1]_ρ))` along
  `BlockShape.ofPair (deg Δ.terminal q) (deg Δ.initial q)` at `ω` of which `Z(Δ)_ω` is a
  quotient.
- `KPProductCalculus.exists_terminalSplit_product_of_socle hcalc hrev Δ hb hqc he q hq hqm hZ
  hZI hZT`: the same conclusion from `IsKPSegmentSocle` alone, under
  `hrev : KPSegmentSocleReversedHeadFor …` and the reducibility exponent `he`. The subsegments
  have the base, rank and exponent of `Δ`, so `he` applies to them.
- `kpSegmentSocleReversedHeadFor hζ H hH hn hA c hc ψ hψ D ε`: the Kazhdan–Patterson covers
  `steinbergKPCocycle (hc s) (ψ s) n hn hA H 0` twisted by `determinantTwist H c` (for `H` the Hilbert pairing or its inverse) satisfy
  `KPSegmentSocleReversedHeadFor`.

## Proofs

- `prod_kpBlockScalar_initial_terminal`: the three products are products over `Fin (b - a + 1)`,
  `Fin q` and `Fin (b - a + 1 - q)` of the values `g k` on the members of `Δ` at `k`, `k` and
  `q + k` (`KPSegment.initial_member` is definitional, `KPSegment.terminal_member` shifts the
  index). `Finset.prod_range_add` splits the first product.
- `segmentSocle_scalar`: the normalized induction of the tensor product witnessing
  `IsKPSegmentSocle` is a product of the members (`IsKPInducedProduct.of_isGenuineMetaplecticTensorProduct`),
  and `IsKPInducedProduct.blockScalar` gives its central character values, with the comparison
  with trivial cochain supplied by `KPProductCalculus`. The members are irreducible
  (`KPSegment.member_isIrreducible`).
- `kpScalarPowerValue_segmentSocle` is `KPSegment.kpScalarPowerValue_of_socle`, with the
  standing hypotheses taken from `KPProductCalculus`.
- `isIrreducible`: the socle in `IsKPSegmentSocle` is irreducible by definition.
- `exists_initialSplit_product`: `ω` is genuine by `segmentSocle_scalar`, and its value at the
  lift of `a ^ n I` is the product of the block scalars of `Δ`, which by
  `prod_kpBlockScalar_initial_terminal` and `kpScalarPowerValue_segmentSocle` for the two
  subsegments equals `kpScalarPowerValue ZI a * kpScalarPowerValue ZT a`. So
  `KPProductCalculus.exists_pair` gives a product at `ω`; its witness is a metaplectic tensor
  product `τ`, and `KPSegment.isSubrepresentation_initialSplit_of_isKPSegmentSocle` (with
  induction in stages from `KPProductCalculus`) embeds `Z(Δ)_ω` in the induction of `τ`, which
  is itself a product.
- `exists_terminalSplit_product`: the same, with the factors in the opposite order (the scalar
  product commutes), and `KPSegment.isQuotient_terminalSplit_of_isKPSegmentReversedHead` for the
  quotient map.
- `exists_terminalSplit_product_of_socle` applies `hrev` to `Δ`, `Δ.initial q hq` and
  `Δ.terminal q hqm` and then `exists_terminalSplit_product`.
- `kpSegmentSocleReversedHeadFor` is the Library theorem `IsKPSegmentSocle.isKPSegmentReversedHead`
  (module `KPSegmentReversedEmbedding`) applied to the proved Proposition 7.2,
  `kpSegmentSocleHead` (module `KPSegmentSocleHeadProof`).
