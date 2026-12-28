# The earlier input from earlier comparisons

This module states `ComparisonEarlierInputStatement`. It reduces the earlier
input `LocalSystem.EarlierInput` of the late stages of the classification
(module `Langlands.Endoscopy.Classification.LateStages`) to two families of
hypotheses at the keys of the late global calculation. The first is an earlier
global comparison satisfying
[`EarlierComparison.Comparison`](EarlierLocallyDiscrete.md). The second is
the second endoscopic character relation.

Sources:

- J. Arthur, *The Endoscopic Classification of Representations: Orthogonal
  and Symplectic Groups*, AMS Colloquium Publications 61, 2013, §§7.3–7.4,
  especially Lemma 7.3.2 (printed p. 405), (7.4.7)–(7.4.16) and
  Proposition 7.4.3 (printed pp. 418–424).
- C. P. Mok, *Endoscopic classification of representations of quasi-split
  unitary groups*, arXiv:1206.0882v5, §8.4, (8.4.1)–(8.4.10).

## The statement

Fix a local system `L` over `W` and an index `G`. Recall that
`L.GlobalCase G ψ` holds when `G` has positive standard degree, the parameter
`ψ` is not tempered and the key `G.key ψ` is distinct and good in the table at
`G.extension`. `L.EarlierInput G` asks that for every such `ψ` there be a
fibre `F` at `G.key ψ` of the transfers `L.transfer G.extension` with
`F.Discrete` and `F.Earlier`.

`ComparisonEarlierInputStatement` assumes, for every `ψ` with
`L.GlobalCase G ψ`:

- `(L.transfer G.extension).ECR2 (G.key ψ)`, the second endoscopic character
  relation at the key (`PacketTable.Transfers.ECR2`, module
  `Langlands.Endoscopy.Classification.LocalPackets`);
- an earlier comparison `C : (L.transfer G.extension).EarlierComparison
  (G.key ψ)` (module `Langlands.Endoscopy.Classification.EarlierComparison`)
  with `C.Comparison`.

It concludes `L.EarlierInput G`.

`C.Comparison` collects the global inputs of the earlier comparison of
Arthur (7.4.7)–(7.4.12) and Mok (8.4.1)–(8.4.6): the spectral expansion of
the discrete part, the stable multiplicity formula, the factorization of the
stable linear forms, the vanishing of the proper Levi contribution, the
independence of characters away from the distinguished place, the prescribed
auxiliary coefficients and the matched distinguished factor. It does not
include `EarlierComparison.Inputs.selected`, finiteness of the discrete
summands at each selected auxiliary label. The statement covers every group
kind, including the even orthogonal one.

## Mathematical content

Fix `ψ` in the global case and an earlier comparison `C` at its key with
`C.Comparison`. The fibre `C.fibre` is the witness.

1. `EarlierLocallyDiscreteStatement` (module
   `Langlands.Endoscopy.Classification.EarlierLocallyDiscrete`) gives
   `C.fibre.Earlier` and `C.fibre.LocallyDiscrete`. The product identity
   retains the global orbit factor on both sides of Arthur (7.4.8).
2. The first part of `LateComparisonStatement` (module
   `Langlands.Endoscopy.Classification.LateComparison`) turns `ECR2` at the
   key and `C.fibre.Earlier` into the late identity `C.fibre.Extracted`.
3. The key has positive degree, since `(G.key ψ).G = G`. So
   `PositiveLocallyDiscreteStatement` (module
   `Langlands.Endoscopy.Classification.PositiveLocallyDiscrete`) turns
   `LocallyDiscrete` and `Extracted` into `C.fibre.Discrete`. Arthur uses
   spectral finiteness in (7.4.16) to identify the other side. Here the
   finite combination on the packet side, together with character
   independence, gives finiteness on the selected spectral side.

## Scope

This is a conditional reduction: the hypotheses `ECR2` and `C.Comparison`
are not proved here. In Arthur's argument, the global inputs collected in
`C.Comparison` come from the stabilized trace formula applied to a
globalization of the local parameter (§7.3, Lemma 7.3.2, printed p. 405, and
§7.4 from (7.4.7), printed p. 418). An application must supply that
globalization and verify automorphic occurrence and the multiplicities of
the discrete terms. The local representation data in the conclusion alone
do not establish these facts.
