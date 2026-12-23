# Common coordinates of the mixed scalar equation from the row labels

In the mixed case (4c) of Lemma 7.2.3 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets*, §7.6, the scalar
equation of the induction step is read in common coordinates
`MixedScalar.Coordinates L c C` (module `MixedScalar`) for a derivative chain `C`
of the case `c`. Their cuspidal label is the standard-module label `δ` of the
supercuspidal representation `ρ` of the chain, i.e. the Weil class `C.ρ`. This
module supplies that label from the block and segment labels
`Z : StarRowLabels c` of the module `StarMatchedRow`. The paper uses the label
without naming it: `ρ` is the supercuspidal representation with Langlands
parameter `C.ρ`.

## Declarations

In the namespace `MixedScalar.Coordinates`, for a case
`c : StarPacketCase (L.ops G.extension) S W (starScope L G (A.domain _))` and a
chain `C : StarChain c.X.φ₀ c.X.p₀`:

- `source_of_labels Z hδ`: if `Z.Z.f δ = C.ρ`, then
  `matrixConstituents (c.mark.ordinary.weil δ) = {c.blocks.basis C.ρ}`. This is
  the field `Z.ordinary δ` rewritten by `hδ`.
- `ofLabels Z names tensor δ hδ pres infinitesimal`: the coordinates
  `ofSource names tensor δ (source_of_labels Z hδ) pres infinitesimal` of the
  module `MixedKeyNames`. Its names are `names` and its cuspidal label is `δ`.

## Statement

`StarRowCoordinatesStatement` says: for a local system `L`, an index `G`, a common
field `A`, a case `c` in the scope `starScope L G (A.domain _)`, row labels
`Z : StarRowLabels c`, a chain `C` and names `names : MixedKeys.Names c`, assume

- `MixedKeys.TensorTraces c names.block`: the block `names.block (b,l,m)` has, at
  every key, the character of `ρ_b ⊠ S_l ⊠ S_m` for the GL label and the labels
  of the original parameter;
- the table `L.table G.extension` presents the residual key `c.pres.residual`;
- `JacquetGamma.Infinitesimal c.X.D.factors`;
- some `δ` has `Z.Z.f δ = C.ρ`.

Then there are coordinates `X : MixedScalar.Coordinates L c C` with
`X.names = names` and `Z.Z.f X.b = C.ρ`.

The coordinates `ofLabels Z names tensor δ hδ pres infinitesimal` have these
properties. The label hypothesis is the last clause of
`StarSegmentIndexStatement` (module `StarSegmentIndex`), which gives a unique such
`δ` for every chain when the segment data of `A` are indexed.
