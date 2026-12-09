# Descent of a rational family through a target embedding

`RationalFamily.exists_imageDescent` is a compact-picture argument for passing to the
target image, as needed in the comparison of intertwining operators on block inductions
and on refinements of those inductions. Suppose a family of injective intertwiners is
induced by a fixed linear map on the compact charts, and the original numerator lands
in the respective image at every parameter. Inverting each intertwiner on its image
gives the descended numerator. Its equivariance follows from injectivity.

At the zero parameter the composite of compact restriction with the chart map is
injective, by injectivity of the intertwiner and of compact restriction
(`compactRestriction_injective`, from Iwasawa decomposition), so it admits a linear left inverse. Compact extension shows that the
restrictions of induced vectors form the same subspace at every parameter. Composing
the left inverse with compact restriction therefore gives a fixed map that recovers
the compact restriction of each descended numerator. Postcomposition with this map
preserves polynomiality. The denominator is kept, so regularity transfers, and a
nonzero original value forces a nonzero descended value.
