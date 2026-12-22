# Realizing both central signs

`jacquetCentral` proves `JacquetCentralStatement` for the odd, empty case of Lemma 7.1.3(3) of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), pp. 120–122. The proof is organized in private lemmas of the namespace `JacquetCentral`.

## Extending a character by a constant bit

The lemma `extend` takes good families `F₀` on `ι` and `G` on `ν`, an equivalence `f : ι ⊕ κ ≃ ν`, and assumes that `G`-isomorphism between old indices implies `F₀`-isomorphism, that no old index is `G`-isomorphic to a new one, and that `κ` has even cardinality. Every additive character `χ` of the component group of `F₀` and every bit `b` then give a character `ψ` of the component group of `G` with `ψ` equal to `χ` on the old generators and to `parityCharacter b` on the new ones.

Pull `G` back along `f` to a good family `F` on `ι ⊕ κ`. Apply `GoodFamily.exists_extension` with the constant bit `b`. The new indices are pairwise compatible with a constant bit, and the sum of the bits vanishes because `κ` has even cardinality. To return to the original indexing, precomposition with `f` on vectors followed by the quotient map of `F` sends each generator of `G` to the corresponding generator of `F`. It vanishes on the isomorphism relations and on the central relation of `G`, so it descends to the component group of `G`. The character `ψ` is the extended character composed with this descended map.

## The occurrence with a prescribed sign

The lemma `occurrence` applies `extend` to the families at the residual key and at the new key, reindexed by the presentation's `places`. Since `p.t = 1`, every inserted block is the block `j` of the presentation. The compatibility follows from `keeps`. If an old index were isomorphic to an inserted one, then `keeps` and `inserts` would place an old block of the residual parameter equal to `p.gl j`. The `support` field would then put a block on the GL line of the original inducing parameter, against the emptiness hypothesis. The inserted indices are a product with `Bool`, of even cardinality. The extended character starts from the pairing of the occurrence `d`.

Surjectivity of the new pairing (`PairingBijection`) gives an occurrence at the new key whose pairing is `ψ`. Surjectivity of `matchOcc` writes it as `matchOcc ⟨d', s⟩`. The sign restriction in `R.Realizes` shows that the pairings of `d'` and `d` agree on the old generators, so they coincide by `GoodFamily.addChar_ext`. Injectivity of the old pairing gives `d' = d`. The sign of `matchOcc ⟨d, s⟩` at the first inserted copy is then `parityCharacter b`.

## The tempered constituent embeds in the central induction

The lemma `central` shows that the label of every summand `s` over `d` satisfies `HNTTempered`. The first component of `TemperedSubset` at the new key makes the label of `matchOcc ⟨d, s⟩` tempered, and `Counts.preserves` identifies it with the label of `s`. The branch for even `b` is excluded by oddness. In the odd branch, the summand inclusion of the splitting in the first component of `R.Realizes`, composed with the equivalence of the field `model`, maps the representation into the induction of the central segment against the tail. It is injective because the summand projection is a left inverse of the inclusion and the equivalence is injective.

## Ambient summands and distinctness

The lemma `inducing` transports the standard module of the marked highly non-tempered summand to the inducing occurrence, through the equalities `c.T.inducing` and `c.mark.inducing` of star members. The lemma `realizesSign` combines the occurrence of `occurrence` with `central`. The field `tadic` of `ExistenceInputs` then gives an ambient summand `r` into whose standard module the label embeds. The field `ag` makes this a standard module, since the multisegment is positive and the label is tempered.

The bits `0` and `1` give the signs `1` and `-1`, which yields `RealizesSign 1` and `RealizesSign (-1)`. Each of the two ambient summands is highly non-tempered. If they coincided, the uniqueness hypothesis on the tempered tail at fixed positive data would equate the two tempered labels. `Counts.preserves` and the injectivity of `toSupport` from `TemperedSubset` would then identify the two occurrences `matchOcc ⟨d, s⟩` and `matchOcc ⟨d, s'⟩`. Their signs `1` and `-1` would be equal, a contradiction.
