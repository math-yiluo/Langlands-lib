# Reflection of orbital indices in products

J. Arthur, *A stable trace formula I. General expansions*, §2,
pp. 30–31, uses the product of an original invariant index with
a bounded class at the added places. This module derives a test
for the original index to be orbital when its product is orbital.
The measure normalization is that of §1, (1.4).
`DistributionBasis.MeasuredOrbit` asks for a representative in
the height domain and a centralizer quotient measure realizing
the orbital vector with a nonzero ratio and convergence on every
test.

`GlobalCentralExtension.point_of_measured_product` chooses an
original test on which the basis vector is nonzero. On the added
places the given measured class is nonzero on some finite Hecke
test by the bounded orbital nonvanishing theorem. After cutting
that test by the inverse image of any clopen set in the quotient,
the product is the same cut of the tensor test. The pairing
identity identifies the two evaluations up to the fixed original
value. `OrbitalEvaluation.meet` applies on the second countable
zero-dimensional quotient at the added places. It gives a point
of the enlarged orbit lying over the prescribed Borel conjugacy
class where the tensor is nonzero. The quotient class identifies
the added factor, and the formula for the tensor forces the
original restriction into the height domain.

`RawSource.product_orbit` uses the central extension and character
condition supplied by the raw source. The orbital restriction
theorem gives an original class, and the shared point identifies
the enlarged orbit with its product with the given added factor.
`RawFamilies.reflects_of_measures` uses injectivity of the indexed
product to identify the original basis index. It asks for measures
at all enlarged orbits outside the unipotent part.

For `RawFamilies.remaining_of_measures` only the elliptic orbits
outside that part need enlarged measures. The product
identification and `RationalAdjustment` give a rational elliptic
witness at the original places. Both applications require the
conjugacy measure statement, the finite Hecke subspace inclusion
and measured added classes. The arithmetic adjustment is available
in particular under compactness of the added central images.
