# Proof of the common coordinates from the row labels

The theorem `starRowCoordinates` proves `StarRowCoordinatesStatement` of the module
`MixedRowCoordinates`. That statement chooses the coordinates of the scalar equation
in the mixed case (4c) of Lemma 7.2.3 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets* (arXiv:2410.13504v3, §7.6).
There the cuspidal label is the label of the supercuspidal representation `ρ` of
the derivative chain.

Given the row labels `Z`, the names `names` with `tensor`, the presentation
`pres`, the infinitesimal data and a label `δ` with `Z.Z.f δ = C.ρ`, the proof
takes the coordinates
`MixedScalar.Coordinates.ofLabels Z names tensor δ hδ pres infinitesimal` of the
module `MixedRowCoordinates`. The construction `ofLabels` unfolds through
`ofSource`, `ofTensor` (module `MixedKeyNames`), `ofBasis` and `ofFamily` (module
`MixedScalarCoordinates`). `ofFamily` sets the field `names` to `names` and the
field `b` to `δ`. So `X.names = names` holds by `rfl`, and `Z.Z.f X.b = C.ρ` is
`hδ`.
