# Flatness and surjectivity of the toral quotient

`toralCoverFlat` applies `toralCoverFlat_of` to `toralCoverFree` with the
field and the character lattice in the same universe, as required by the
scheme map in `ToralCoverFlatStatement`.

The basis over the Weyl invariants exhibits the toral algebra as a free
module. The algebra is nonzero, so the module is faithfully flat. The lemma
`RingHom.faithfullyFlat_algebraMap_iff` gives faithful flatness of the
inclusion of invariants. By `flat_and_surjective_SpecMap_iff` its map on
spectra, which is `(toralCover k P).left`, is flat and surjective. This
argument also applies to the one-element basis for the trivial Weyl group.
