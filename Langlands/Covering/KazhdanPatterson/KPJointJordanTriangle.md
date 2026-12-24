# Signed triangular cancellation after averaging the positive centre

The map `jointTriangle` varies the normalized upper triangular parameter
at one infinite place, retaining all complementary components. Reading
the upper right entry and dividing by the positive normalizing factor
provides a continuous left inverse in the local model. The triangular
map is a closed embedding, and so is its composition with insertion into
the product of the infinite groups.

Under the signed mass identity, `signed_triangle_compact` proves
integrability and zero integral on this line after restricting the scalar
average to a compact set. The diagonal entries must have equal modulus.
The compact average is a compactly supported spherical test, and the
closed embedding gives compact support on the line. The Fubini argument
of `integral_compact_average` exchanges the integrals. Each translate
vanishes after integration by `signed_equalModulus_triangle`.

For `signed_triangle_average` the scalar parameter runs through the whole
positive group. The local determinant radius is constant along the line.
`compact_restriction_radius` recovers the scalar parameter from that radius
and the radius of the translated matrix, so all contributing parameters
lie in a single compact image of the support. Restricting to this image
leaves every value on the line unchanged and proves the same result for
the full average. The argument applies to locally finite averaging measures.
