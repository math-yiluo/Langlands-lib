# Fibre ampleness for invertible modules

The theorem `Langlands.AlgebraicGeometry.Picard.properFibreAmpleSpreading`
spreads ampleness of a specified locally free rank-one line bundle from a
fibre of a proper morphism over a locally Noetherian base to the preimage of
an affine neighbourhood. This module transfers that statement to invertible
modules and the ampleness predicate `Scheme.Modules.IsAmple` of the pinned
`WeilConjectures` package.

- `modelLineBundle` regards an invertible module as a line bundle, using
  its local isomorphisms with the structure sheaf.
- `modelLineBundle_isAmple_iff`: the two ampleness predicates agree. The
  line-bundle version uses trivialization opens of sections of the iterated
  tensor powers `Langlands.Scheme.Modules.tensorPow`. The module version uses
  nonvanishing loci of sections of `L.tensorPow n`. The tensor comparison
  `Langlands.AlgebraicGeometry.Modules.monoidalTensorIso` identifies the two
  powers. The trivialization open of a section is its generating locus, and
  for an invertible module this is its nonvanishing locus by
  `mem_generatingLocus_iff_nonvanishing`.
- `exists_moduleIsAmple_fibreNeighbourhood` is the spreading theorem for
  invertible modules: ampleness on the fibre over `s` gives an affine open
  neighbourhood `V` of `s` such that the restriction to the preimage of `V` is
  ample.
- `moduleIsAmple_of_closedFibre`: over a Noetherian local ring, ampleness on
  the closed fibre gives ampleness on the whole scheme. Every open
  neighbourhood of the closed point is the whole spectrum. So the
  preimage of `V` is all of `X`, and pullback along the inverse of its
  inclusion transfers ampleness back to `X`.
