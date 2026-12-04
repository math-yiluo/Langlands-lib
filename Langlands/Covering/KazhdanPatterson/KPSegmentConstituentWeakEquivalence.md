# Weak equivalence of segment constituents at different central characters

This module works with the Kazhdan–Patterson covers
`G s = (K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)`, with coefficients
the `n`-th roots of unity, local splitting topologies `(D s).topology` and the
faithful coefficient character `ε`. Weak equivalence (`IsKPWeaklyEquivalent`, from
`KPWeakEquivalence`) means isomorphism after a twist by `χ ∘ det ∘ p` for a
character `χ` of `Fˣ` with `χ ^ n = 1`. The declarations are in the namespace
`Langlands.KazhdanPatterson`.

## Socles and heads of weakly equivalent representations

`kpWeaklyEquivalent_of_isIrreducibleSocle` takes genuine representations
`P`, `P'`, `Z`, `Z'` of `G r`. If `P` and `P'` are weakly equivalent, `Z` is the
irreducible socle of `P` and `Z'` is the irreducible socle of `P'`
(`IsIrreducibleSocle`), then `Z` and `Z'` are weakly equivalent.

Proof. Write `P'` as isomorphic to the twist of `P` by `χ`. Twisting preserves
the irreducible socle relation (`Classification.isIrreducibleSocle_twist_iff`), so
the twist of `Z` is the irreducible socle of the twist of `P`. Then it is also the
irreducible socle of `P'` (`IsIrreducibleSocle.of_equiv`). In particular it is an
irreducible subrepresentation of `P'`.
`IsIrreducibleSocle.nonempty_equiv_of_subrepresentation` identifies it with `Z'`,
so the twist of `Z` by `χ` is isomorphic to `Z'`.

`kpWeaklyEquivalent_of_isIrreducibleHead` is the same statement for irreducible
heads (`IsIrreducibleHead`), with irreducible quotients and
`IsIrreducibleHead.nonempty_equiv_of_quotient` in place of subrepresentations.

## One segment at two central characters

`KPSegment.socle_weaklyEquivalent` takes the following data:

* a segment `Δ` (`KPSegment`) whose base is irreducible;
* the hypotheses that `H` is skew, that `a` pairs trivially with every `b`
  under `H` exactly when `a` is an `n`-th power, and that `G s` is the torus
  pairing `torusPairing H c` on the diagonal torus;
* central characters `ω` and `ω'`, which may differ;
* representations `Z` and `Z'` with `IsKPSegmentSocle … Δ ω Z` and
  `IsKPSegmentSocle … Δ ω' Z'`.

It concludes that `Z` and `Z'` are weakly equivalent.

Proof. By definition, `Z` is the irreducible socle of the normalized induction of
a metaplectic tensor product `τ` of the ascending members `Δ.factors` at `ω`, and
likewise `Z'` with `τ'` at `ω'`. The members are irreducible
(`KPSegment.member_isIrreducible`). The family `Δ.factors` is blockwise weakly
equivalent to itself (`KPBlockwiseWeaklyEquivalent`, by `isKPWeaklyEquivalent_of_iso`
with the identity). The Library theorem
`kpInduced_weaklyEquivalent_of_weakBlockEquivalence` (in
`KPInducedProductWeakEquivalence`) then makes the two normalized inductions weakly
equivalent, and `kpWeaklyEquivalent_of_isIrreducibleSocle` passes this to `Z` and
`Z'`.

`KPSegment.head_weaklyEquivalent` is the same statement for representations
`L(Δ)_ω` and `L(Δ)_ω'` (`IsKPSegmentHead`), with irreducible heads.

`KPCuspidalSegment.socle_weaklyEquivalent` and
`KPCuspidalSegment.head_weaklyEquivalent` state the same for a cuspidal segment
`Δ` (`KPCuspidalSegment`), whose base is irreducible by definition. They apply the
segment statements to the underlying segment.

## Constituents up to the central character

`KPCuspidalSegment.IsSocleRepresentation Δ X` says that `X` is a representation
`Z(Δ)_ω` for some central character `ω`, that is,
`∃ ω, IsKPSegmentSocle … Δ.val ω X`. `KPCuspidalSegment.IsHeadRepresentation Δ X`
says the same for `L(Δ)_ω`. These are the conditions that the ordered products
`KPMultisegmentOrdering.IsSocleProduct` and `IsCosocleProduct` (in
`KPMultisegmentProduct`) impose on each factor.

`KPCuspidalSegment.IsSocleRepresentation.weaklyEquivalent`: under the hypotheses on
`H` and the torus, any two representations `X` and `Y` with
`Δ.IsSocleRepresentation X` and `Δ.IsSocleRepresentation Y` are weakly
equivalent. `KPCuspidalSegment.IsHeadRepresentation.weaklyEquivalent` is the same
statement for `L(Δ)`. Both follow from the cuspidal statements of the previous
section.

## Source

E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a non-archimedean local
field*, Represent. Theory 27 (2023), 1041–1087. Weak equivalence is Definition 4.2
(printed p. 1063). Proposition 7.2 (printed p. 1082) defines `Z(Δ)_ω` and
`L(Δ)_ω` for every compatible character `ω` as the socle and cosocle of `Π(Δ)_ω`.
After Definition 7.3 (printed p. 1083) the paper observes that the weak
equivalence classes of `Z(Δ)_ω` and `L(Δ)_ω` depend only on the weak equivalence
class of `Δ` and not on `ω`. This module proves the part of that remark about
`ω`, for a fixed cuspidal segment.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)
