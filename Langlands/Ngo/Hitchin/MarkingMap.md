# The marking group covers the forgetful kernel

For the passage between presentations of the Picard group in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §§4.9 and 5.6, write
\(f\) for the forgetful homomorphism. `marking_hom` constructs
\(q:J_x\to\ker f\) by equipping the trivial bundle with a frame.
`Marks` specifies its image on every test.

The class at the universal point of \(J_x\) defines the map to the
framed model. Naturality follows from `framedUnit_restrict`. To check
multiplication, take a contracted product of two trivial torsors and
trivialize its output by the product of the two unit sections.
Equivariance in each factor sends the product of two marked points to
the induced frame on the contracted product. Forgetting the frame
gives the same image for all points of the marking group, hence the
identity. The map therefore factors as a homomorphism through the kernel.

`Marks.locallySurjective` represents a point of the kernel by a framed
torsor. The unframed class is trivial, so `cover_of_trivial` provides
local sections of its underlying bundle. A section pulls back along the
curve isomorphism and trivializes the torsor. Transport the frame by
the inverse trivialization and apply `frameEquiv` in reverse to get
the desired local lift.
