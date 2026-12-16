# A marking in a polarized isogeny class

`MarkedFrame` specifies a rational isomorphism from the virtual datum attached to a fixed point to the chosen reference datum. The isomorphism intertwines the action and Frobenius and carries the polarization line to the reference line in the sense of `VirtualDatum.MarkedBy`.

The source orbit is measured at the Hecke level. Its image under the marking is represented by the chosen away frame precomposed with right multiplication by the inverse of the away coordinate. At the characteristic prime the frame on dual rational Dieudonné modules is tested on the pullback of every integral vector along the inverse of the same marking, since the Dieudonné functor is contravariant. The resulting integral locus is the reference lattice translated on the right by the inverse of the adjusted crystalline coordinate.

`markingShift` selects a comparison of the residue embeddings by `exists_periodShift`. `markingBack` undoes one step of the twisted Frobenius action on conjugators. Iterating it by the shift selects the adjusted coordinate. This convention uses the one-step Frobenius of `IsVirtualFrame` and the cotangent comparison with the quotient by Frobenius.
