# Cameral transfer for the endoscopic reduction

This module connects the common frames in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, Proposition 2.5.1, pp. 37–38, with the datum
`TorsorDatum` of §§1.8–1.9.

## Characteristic bound

A simple root for the inherited endoscopic positive system is positive
in the ambient system, so its ambient height is at least one. Inductively
adding simple roots gives `IsKappaBase.height_le` on all positive roots,
by additivity of the two heights. Each negative root contributes zero to
the supremum of the natural parts of height plus one. The endoscopic
bound is therefore at most the ambient bound, also for an empty root
system. Thus the characteristic hypothesis on p. 8 passes to the
endoscopic datum by `IsKappaBase.goodCharacteristic`.

## Common frames and the induced homomorphism

`TorsorDatum.IsTransfer.framed` proves `Cameral.IsFramedTransfer` for the
quotient map. Its chart formula is the formula defining `IsTransfer`.
To match a label, apply `kappaTransfer` with the component group acting
through its identity homomorphism. This keeps the torsor translation,
and `kappaTransfer_lattices` gives equality on characters, including
the Weyl correction.

Assuming `CameralTwistedTransferStatement`, `IsTransfer.onRootGroups`
now gives transfer between the groups representing the root subfunctors.
`IsTransfer.onCentralizers` uses the comparisons with the two root models
to supply the evaluations. In an application to the Kostant stabilizers,
the comparisons are the isomorphisms specified by
`CameralTwistedComparisonStatement`.

For any such `r : Cameral.HasTransfer …`, `r.hom` selects the unique
map with the evaluation property. `r.atParameter c` composes the
canonical isomorphism for iterated base change with the pullback of
this map, so its source is the group over the composite parameter.
`r.isIso` and `r.atParameter_isIso` give invertibility of both versions
when the ambient parameter lies in the regular semisimple open.
