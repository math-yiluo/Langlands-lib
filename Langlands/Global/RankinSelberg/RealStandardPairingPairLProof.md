# Pair \(L\)-factor denominators of paired real standard modules

Module: `Langlands.Global.RankinSelberg.RealStandardPairingPairLProof` (namespace
`Langlands.Global.RankinSelbergGlobal`).

The theorem `realStandardPairingPairL` has type `RealStandardPairingPairLStatement`, the local
pairing premise of
[RealPlaceContragredientPremises](RealPlaceContragredientPremises.md). It has no hypotheses and
no universe parameters.

## Statement

Write \(I(ds)\) for `realStandardKFinite n ds`, the space of \(O(n)\)-finite vectors of the
Library's real standard module of the block list `ds`. It carries right translation
`realStandardRep n ds` by \(O(n)\) and the right-derivative action `realStandardLie n ds` of
\(\mathbb{C} \otimes_{\mathbb{R}} \mathfrak{gl}_n(\mathbb{R})\).

`RealStandardPairingPairLStatement` says the following. Let `ds` and `dds` be lists of real
blocks of total rank \(n\) (`realRank`) such that \(I(ds)\) and \(I(dds)\) are irreducible
\((\mathfrak{g}, K)\)-modules (`IsIrreducibleGKModule`). Let
\(P : I(ds) \times I(dds) \to \mathbb{C}\) be a nonzero bilinear form that satisfies
`IsRealStandardInvariantPairing n ds dds P`. That is, \(P(kf, kh) = P(f, h)\) for
\(k \in O(n)\), and \(P(Xf, h) + P(f, Xh) = 0\) for real matrices \(X\). Then for every list
`xs` of real blocks,

- `realPairLFactor dds xs` and `realPairLFactor (ds.map dualBlock) xs` have the same
  denominator, and
- `realPairLFactor xs dds` and `realPairLFactor xs (ds.map dualBlock)` have the same
  denominator.

Here `dualBlock` is `RealLocalJacquet.dualBlock`.

## The implemented proof

The proof is the single term

```lean
realStandardPairingPairLReduction realStandardDualPairing realStandardIntertwinerPairL
```

It combines three Library theorems.

- `realStandardPairingPairLReduction`, in
  [RealStandardPairingReduction](RealStandardPairingReduction.md), proves
  `RealStandardPairingPairLReductionStatement`, which is the implication
  `RealStandardDualPairingStatement → RealStandardIntertwinerPairLStatement →
  RealStandardPairingPairLStatement`.
- `realStandardDualPairing`, in [RealStandardDualPairingProof](RealStandardDualPairingProof.md),
  proves `RealStandardDualPairingStatement` (duality). For every list `ds` of rank \(n\) with
  \(I(ds)\) irreducible, it gives an invariant bilinear form on
  \(I(ds) \times I(ds.\mathrm{map}\ \mathrm{dualBlock})\). Every nonzero vector of the second
  factor pairs nontrivially with some vector of the first.
- `realStandardIntertwinerPairL`, in
  [RealStandardIntertwinerPairLProof](RealStandardIntertwinerPairLProof.md), proves
  `RealStandardIntertwinerPairLStatement` (factor invariance). Let `es` and `es'` have rank
  \(n\), let \(I(es)\) and \(I(es')\) be irreducible, and let
  \(T : I(es) \to I(es')\) be a nonzero intertwiner. Then `es` and `es'` have pair
  \(L\)-factors with the same denominator against every list of real blocks, in either slot.

The two premise statements are stated in
[RealStandardPairingPremises](RealStandardPairingPremises.md).

The reduction argues as follows; its page gives the details. The separating form from duality
identifies \(I(ds.\mathrm{map}\ \mathrm{dualBlock})\) with the \(O(n)\)-finite dual of
\(I(ds)\). That dual is irreducible by `RealContragredient.isIrreducible_kDual`, so
\(I(ds.\mathrm{map}\ \mathrm{dualBlock})\) is irreducible too. The given form \(P\) then defines
\(h \mapsto P(\cdot, h)\), a nonzero intertwiner from \(I(dds)\) into that dual. Composing it
with the identification gives a nonzero intertwiner
\(I(dds) \to I(ds.\mathrm{map}\ \mathrm{dualBlock})\). Factor invariance applied to this
intertwiner, with `es = dds` and `es' = ds.map dualBlock`, gives both equalities of
denominators.

The theorem's axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Provenance

The theorem is internal to the Library: it is the composition of the three Library theorems
above and cites no literature directly. The mathematical sources of duality and factor
invariance (Knapp 1994; Knapp 1986, Chapter VII) are discussed in
`RealStandardPairingPremises.md`. The role of the local pairing premise is discussed in
`RealPlaceContragredientPremises.md`.
