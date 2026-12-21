# From the ambient model to a rational Levi

`of_ambientData` derives the local Levi conclusion from `Ambient` and
the two invariant functionals in `LeviDirections`, under the Weyl order
hypothesis. Use `exists_regular_direction` to combine the functionals
into one invariant functional nonzero on all roots. Transport it across
the ambient character identification and descend its dual cocharacter
by `exists_direction_of_weight`. The root identification gives regularity
on the split torus. Maximality descends from the separable closure
because the inclusion on the generic fibre is closed.

The rational cocharacter yields a rational Borel by `quasiSplit_of_direction`
and a Galois-compatible pinning by `regularPinning` and
`preserves_regularPinning`. The character identification, root bijection
and pairing identity from `Ambient` give the coordinates for the entire
root system. Their compatibility is exactly the given character-action
equation. The integral torus has the required generic identification by
the identity map. These data supply all the hypotheses of `of_ambient`.
