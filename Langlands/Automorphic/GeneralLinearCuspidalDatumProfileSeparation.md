# Separation by projected height profiles

The pseudo-Eisenstein tests in the unfolded pairing of Mœglin–Waldspurger, *Spectral Decomposition and Eisenstein Series*, §II.1.12, use compactly supported profiles in the relative split coordinates. In the block datum, `exists_cuspidalDatumCoordinates` realizes those coordinates through an injective linear map `Φ` into the space of block determinant heights.

`exists_cuspidalDatumMellinProfile` extends a smooth compactly supported function from the relative coordinates to the block height space. The proof composes with a linear left inverse of `Φ` and multiplies by a smooth bump in the complementary direction. The support lies in the sum of the image of the original support and the bump support.

`GeneralLinearCuspidalDatumProfileSeparationStatement` applies this extension to real-valued smooth compact tests. The vanishing of the pairings against the extended profiles gives the usual test-function criterion for almost-everywhere vanishing of a locally integrable coefficient.
