# Absolutely special points on the apartment of a quasi-split group

Source: Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`:
§7.9.2, printed p. 275 (PDF p. 306), Definition 7.11.1(2), printed p. 278
(PDF p. 309), and Proposition 7.11.4, printed pp. 279–280 (PDF pp.
310–311). The proposition refers to Fact 6.5.1, printed p. 230 (PDF p.
261), and its proof uses Proposition 6.4.11, printed p. 228 (PDF p. 259).
The 1 November 2024 corrections, `kaletha-prasad-2024-corrections`,
SHA-256 `23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`,
leave these items unchanged.

## The statement

`QuasiSplitAbsolutelySpecialStatement` quantifies over a field `k`, a group
`G` over `k` with affine structure morphism, a surjective integer valuation
`v` of `k` (`hv`) with Henselian valuation ring (`hH`), a proof
`hG : IsQuasiSplit G`, building data `B : IntegerValuationBuildingData v G`,
and a torus `Z : TorusCentralizerTorusData B.i` representing the
centralizer `T` of the maximal split torus `B.S`. Absolute specialness is
the predicate `IntegerValuationBuildingData.IsAbsolutelySpecial` of
Definition 7.11.1(2), evaluated on the family `quasiSplitScalarExtensions
hv hH Z hG`, which supplies the embedding of §7.9.2 for every finite
separable extension `ℓ/k`, including `ℓ = k`. The statement is a
conjunction of two parts.

1. Take a finite Galois extension `K/k` and a Galois-compatible pinning
   `P : GaloisCompatiblePinningData k K G` whose torus is a closed subgroup
   (`hjc`) representing the centralizer of `B.S` (`hj`). Let
   `o = B.chevalleyPoint hv hH P hj hjc` be its unadjusted Chevalley point,
   let `w : V B.S` be a real cocharacter of `B.S`, and let
   `x = (rootAnnihilator B.i).mkQ w +ᵥ o` be the translate of `o` by the
   image of `w` in the translation space of the apartment. Then:
   * the image `B.apartmentMap x` of `x` in the reduced building is
     absolutely special exactly when
     `B.IsRootFieldLatticeTranslation hv hH P hj w` holds. This predicate
     says that for every nondivisible relative root `a` and every absolute
     root `β` of the torus of `P` over `K` restricting to `a`, the value
     `a(w)` is an integer multiple of `v_a`, the positive generator of the
     value group of the field of definition of `β`;
   * the image `B.apartmentMap x` is absolutely special exactly when
     `B.IsChevalleyPoint hv hH x` holds, that is, when `x` is the
     unadjusted Chevalley point of some Galois-compatible pinning, over
     some finite Galois extension of `k`, whose torus represents the
     centralizer of `B.S`.
2. Some point of the reduced building `B.ReducedBuilding` is absolutely
   special for the family `quasiSplitScalarExtensions hv hH Z hG`.

These are the equivalences (1) ⇔ (2) and (1) ⇔ (4) of Proposition 7.11.4
and the existence assertion that follows it. In the source, `o` is a
Chevalley valuation in the apartment `A` of the maximally split maximal
torus `T` and `x = o + v`. Condition (2) asks `a(v) ∈ v_a ℤ` for every
nondivisible relative root `a`, with `v_a` as in Fact 6.5.1, and condition
(4) asks that `x` be a Chevalley valuation. Condition (3), that `x = t · o`
for some `t` in the rational points of the adjoint torus `T_ad`, is not
part of this statement.

The proof in the source runs as follows. (1) ⇒ (2): an absolutely special
`x` is special over the field of definition `k_β` of an absolute root `β`
lifting a nondivisible `a`, and over `k_β` the restriction of `β` is a
relative root of type R1, so Proposition 6.4.11 and Fact 6.5.1 give
`a(v) ∈ v_a ℤ`. (2) ⇒ (3): a Galois-stable set of simple absolute roots
identifies `T_ad` with a product of Weil restrictions of the
multiplicative group from the fields `k_β`; elements of `k_β^×` with
valuation `-β(v)`, chosen compatibly with the Galois action, give
`t ∈ T_ad(k)` with `ω_{T_ad}(t) = -v`. By Lemma 6.1.26(1) (printed
p. 209), `t` moves the Chevalley valuation `o` to `o - ω_{T_ad}(t)`, so
`t · o = o + v = x`. (The proof on printed p. 280 takes coordinates of
valuation `β(v)`; with the sign of Lemma 6.1.26(1), which the 2024
corrections retain, that element moves `o` to `o - v`, and its inverse
gives `x`.) (3) ⇒ (4) and (4) ⇒ (1) are immediate: a
`T_ad(k)`-translate of a Chevalley valuation is a Chevalley valuation, and
the embedding of §7.9.2 sends a Chevalley valuation to a Chevalley
valuation over each extension, which is special by Proposition 6.4.11.
Absolutely special points therefore exist.

## Relation to the setting of §7.11

Section 7.11 of the source assumes a perfect residue field and Axiom 4.1.27,
and it defines the embedding `B(G) → B(G_ℓ)` for an arbitrary connected
reductive group through the maximal unramified extensions. The statement
here concerns quasi-split `G` and uses the embeddings of §7.9.2 built
directly by `quasiSplitScalarExtensions`. It assumes neither a perfect
residue field nor Axiom 4.1.27. The family `quasiSplitScalarExtensions`
depends on choices of splitting fields, pinnings and building data over
each `ℓ`. The statement concerns this family; it does not assert that the
family is independent of those choices.

This module states the proposition and does not prove it.
