# The height projection on the fixed Levi flat

`apartmentChamberFrame` proves `ApartmentChamberFrameStatement` in the prescribed coordinates.

The invariant cocharacter supplied by `leviApartmentExtension` defines the given Levi as a centralizer. Its integral direction lies in the fixed apartment. The relative roots of the centralizer are the ambient roots pairing to zero with this cocharacter. Pulling their kernels back to the fixed apartment proves that `apartmentCenter` is the flat of this direction. The corresponding test using all ambient roots gives `central_iff`.

Use `fixedCentralProjection` for the Levi, with the character period from `characterRestrict_periodic`. Every image vector has unique fixed apartment coordinates. Taking these coordinates gives a linear map, and the pairing is evaluation of restricted characters. The fixed character kernel test separates two vectors of the flat by testing their difference against itself. The metric is invariant under the Levi normalizer because a normalizing equation passes to the ambient inclusion.

For spanning, evaluation followed by projection is onto by the retraction property. It suffices by tensor induction to treat pure tensors. The height of a cocharacter evaluated at an inverse uniformizer realizes evaluation on that cocharacter multiplied by a strictly positive logarithm. Rescaling therefore supplies every pure tensor image in the real span.

On ambient fixed characters the projected height reads the original Levi height on the restricted character. This is the ambient twisted height on the Levi element by functoriality. The ambient fixed character kernel test and `central_iff` now give the relative space condition.

Finally take any full apartment vector $x$ and form the sum of its first $d$ translates by the torus action, where $d$ is the character period. Its evaluation agrees with that of $d$ times the lifted projection, by equivariance and the character average formula. Their difference is orthogonal to the full Levi center by `centralApartmentPairing`. Against any fixed central vector all $d$ translates have the same scalar product by invariance of the metric. Cancelling $d$ and using the isometry of the fixed apartment gives the claimed identity.
