# Proof of the comparison of segment labels

`starSegmentIndex` proves `StarSegmentIndexStatement`, the comparison of
segment labels with bounded Weil classes used in the derivative cases of
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §§7.4–7.6. The
argument is a bookkeeping one: it combines the indexing hypothesis
`StarSegmentData.Indexed` with facts already carried by a packet case and
its row labels. It uses no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`.

## Injectivity of the constituent map

Let `e : Λ ≃ {b // A.P.UnitaryClass b}` be the equivalence supplied by
`A.E.Indexed`, with `matrixConstituents (A.E.weil δ) = {(e δ).val}`. If two
labels have the same constituent multiset, the two singletons agree, so
`Multiset.singleton_inj` gives `(e δ).val = (e δ').val`. Then the subtype
elements are equal and `δ = δ'` by injectivity of `e`.

## The common field

Fix a packet case `c` in `starScope L G (A.domain _)` and row labels `Z`.
Its field `c.inRange` holds `InRange G c.key ∧ A.domain c.mark`, and
`A.domain` unfolds to `StarCommonField.Fixes` together with two
heterogeneous equalities. The proof uses two components:

- `c.inRange.2.1.1`, the place equality
  `c.X.D.factors.place c.T.base = A.P` from `StarCommonField.Fixes`;
- `c.inRange.2.2.1`, the heterogeneous equality
  `HEq c.mark.ordinary.weil A.E.weil` of the Weil representatives.

The private lemma `indexedAt` substitutes the place equality, turns the
heterogeneous equality into an ordinary equality and returns the indexing
equivalence over the place of `c`. It holds for the representatives
`c.mark.ordinary.weil`:
`matrixConstituents (c.mark.ordinary.weil δ) = {(e δ).val}`. Together with
`StarRowLabels.ordinary`, which gives the constituent multiset
`{c.blocks.basis (Z.Z.f δ)}`, singleton injectivity yields
`(e δ).val = c.blocks.basis (Z.Z.f δ)` for every label `δ`.

## Tempered base models

For every pair `(b, d)` in the inducing multiset `c.X.φ₀`, the class
`c.blocks.basis b` is a unitary class at the place of `c`. The theorem
`initialBasesExist` gives an `InitialBases c` structure `U`. Its field
`U.block b d` provides temperedness of `U.ρ b`, irreducibility of the
restriction of `U.ρ b` to the Weil subgroup and the constituent identity
`{c.blocks.basis b}` for that restriction. The field `U.second b` gives
triviality on `SL₂`. With dimension `c.X.dim b`, these are exactly the four
conditions of `StarPlace.UnitaryClass`.

## Injectivity, coverage and the derivative chain

The private lemma `cover` is a statement about an equivalence
`e : Λ ≃ {b // P b}`, an embedding `basis : W ↪ B` and a map `f : Λ → W`
with `(e δ).val = basis (f δ)`.

- `f` is injective: if `f δ = f δ'`, then
  `(e δ).val = basis (f δ) = basis (f δ') = (e δ').val`. So `e δ = e δ'`,
  and `δ = δ'` by injectivity of `e`.
- If every `b` occurring in a multiset `φ` has `P (basis b)`, every such
  `b` lies in the image of `f`: surjectivity of `e` gives `δ` with
  `e δ = ⟨basis b, _⟩`. Then `basis (f δ) = basis b`, and injectivity of
  `basis` gives `f δ = b`.

The proof applies `cover` to the transported equivalence, the Weil basis
`c.blocks.basis`, the map `Z.Z.f` and the multiset `c.X.φ₀`. This gives the
first two conclusions for the packet case. For a derivative chain
`C : StarChain c.X.φ₀ c.X.p₀`, the field `C.mem` at the bottom length `C.d`
(with `C.d ≤ C.d ≤ C.t` and equal parity) shows `(C.ρ, C.d) ∈ c.X.φ₀`.
Coverage then gives some `δ` with `Z.Z.f δ = C.ρ`, and injectivity of
`Z.Z.f` makes it unique.
