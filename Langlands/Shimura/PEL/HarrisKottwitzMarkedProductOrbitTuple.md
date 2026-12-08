# An integral Harris tuple with the tame level of a marked product orbit

Take an actual polarized action with the Harris relative dimension, the
rational Lie determinant for the CM-conjugate base map, and adjoint
compatibility for the auxiliary involution. Work over a connected, locally
Noetherian quasi-separated scheme over the CM field, with finite étale
roots of unity and the required Weil transitions. At a geometric point,
suppose the prime component of a full Weil frame carries the reference
lattice onto the integral Tate image. Then `primeFrameTuple` constructs
an integral Harris tuple on the same abelian scheme and with the same
dual witness.

The rational action of this tuple is the original action, and its
polarization is a positive rational multiple of the supplied polarization
after rationalization. `primeFrameTupleAwayLevel` uses these two facts to
attach the tame level from a fixed product orbit for the supplied action and
polarization at the point. Reindexing by the action equality preserves the
orbit's local data. Rescaling the away twist gives compatible frames for
the localized polarization. The extracted tame orbit at the point equals
the away coordinate of the given product orbit.
