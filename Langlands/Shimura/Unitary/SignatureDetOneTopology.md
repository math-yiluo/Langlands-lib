# Topology of the determinant-one signature group and its diagonal torus

The determinant into the circle and the map sending a tuple of circle
coordinates to its diagonal unitary matrix are continuous. For the latter
map, the matrix and its inverse are diagonal, and their entries depend
continuously on the circle coordinates.

For \(n>0\), the determinant has a section obtained by inserting the circle
coordinate in the first position of a diagonal matrix. Starting with the
path from the identity to a determinant-one point supplied by
`exists_signatureUnitary_curve`, divide each point on the path by this
section of its determinant. The corrected path lies in the determinant-one
group and has the same endpoints. Thus `signatureDetOne_pathConnectedSpace`
gives path connectedness of this group.

The kernel of the coordinate product is closed in a compact product of
circles. Its continuous bijection with the determinant-one diagonal torus
is a homeomorphism, `signatureDetOneTorusHomeomorph`. In positive dimension,
correcting the first coordinate by the inverse of the coordinate product
gives a continuous retraction onto the kernel. This proves path connectedness
of the torus. The homeomorphism also supplies the continuous inverse
coordinate map used to show that each integral exponent character is
continuous.
