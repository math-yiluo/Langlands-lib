# Independence of the inducing data along a fixed enumeration

This module works with the Kazhdan–Patterson covers
`G s = (K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)`, as in
`KPMultisegmentProduct`. For an enumeration `d` of a genuine multisegment of
degree `r` (`KPMultisegmentOrdering`) and a central character `ω`, the predicate
`d.IsSocleProduct ω P` says the following in positive length. There are
representations `Z(Δᵢ)_{ωᵢ}` of the segments, each for its own central character
`ωᵢ`, a metaplectic tensor product `τ` of them at `ω` on the segment shape
`d.shape`, built with some comparison of cocycles, and an isomorphism of `P`
with the normalized induction of `τ`. These choices are not unique. This module
shows that the resulting `P` is unique up to isomorphism. The declarations are in
the namespace `Langlands.KazhdanPatterson`.

`KPMultisegmentOrdering.length_pos_of_degree_pos`: an enumeration of positive
degree is nonempty, because the degrees of its segments sum to the degree.

`KPMultisegmentOrdering.IsSocleProduct.nonempty_iso` has the following
hypotheses:

* `H` is skew, `a` pairs trivially with every `b` under `H` exactly when `a` is
  an `n`-th power, and `G s` is the torus pairing `torusPairing H c` on the
  diagonal torus;
* the degree `r` is positive;
* `d.IsSocleProduct ω P` and `d.IsSocleProduct ω P'` for the same enumeration `d`
  and the same `ω`.

It concludes that `P` and `P'` are isomorphic.
`KPMultisegmentOrdering.IsCosocleProduct.nonempty_iso` is the same statement for
the ordered products of the representations `L(Δᵢ)` (`IsCosocleProduct`).

Proof. Since `r > 0`, both realizations have positive length: the degrees of the
segments sum to `r`. So `P` is isomorphic to the normalized induction of a
metaplectic tensor product `τ` of factors `Z i`, and `P'` to that of `τ'` with
factors `Z' i`. For each `i`, `Z i` and `Z' i` are representations of
`Z(Δᵢ)` for possibly different central characters, so they are weakly equivalent
(`KPCuspidalSegment.socle_weaklyEquivalent`, in
`KPSegmentConstituentWeakEquivalence`). The factors `Z' i` are irreducible
(`KPCuspidalSegment.socle_isIrreducible`, in `KPMultisegmentCoarseCompatibility`).
The Library theorem `kpInduced_iso_of_weakBlockEquivalence` (in
`KPInducedProductWeakEquivalence`) then gives an isomorphism of the two normalized
inductions at the common character `ω`. Composing with the given isomorphisms
gives `P ≅ P'`. The proof for `L(Δᵢ)` uses `KPCuspidalSegment.head_weaklyEquivalent`
and `KPCuspidalSegment.head_isIrreducible`.

## Source

E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a non-archimedean local
field*, Represent. Theory 27 (2023), 1041–1087. Theorem 7.5 (printed p. 1084)
asserts that, up to isomorphism, `ζ(m)_ω = (Z(Δ_1) × ⋯ × Z(Δ_k))_ω` and
`λ(m)_ω = (L(Δ_1) × ⋯ × L(Δ_k))_ω` depend only on `m` and `ω` and not on the
enumeration subject to its constraint. This module proves the part of that
assertion for a fixed enumeration: the choices of the representations
`Z(Δᵢ)`, `L(Δᵢ)`, of the metaplectic tensor product and of the comparison do not
change the isomorphism class. The Bernstein–Zelevinsky product is defined in §5.2
(printed p. 1069).
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)
