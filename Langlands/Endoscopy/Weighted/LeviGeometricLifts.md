# Geometric lifts of the rational Levi action

For an ambient Levi preimage `f` in a simply connected derived cover,
`RationalLifts.Decomposition` gives geometric lifts of every rational Levi
point, together with the central factor needed to recover the original
point. It supplies the `RationalLifts` used in `OrbitComparison`. The
field of geometric points is assumed algebraically closed in the existence
theorem.

Write the covering square with inclusions of the two Levis into the
simply connected group and the ambient reductive group. The decomposition
of `DiagramLeviCoverProof.exists_lift` expresses the extension of a rational
point as a product of a point with central ambient image and the image of a
lift. Monicity of the Levi inclusion makes the first factor central in the
Levi on every test scheme.

To control the defects of the lifts, consider an element of the simply
connected group mapping to the ambient centre. Each commutator, also after
base change, lies in the kernel of the central isogeny and hence in the
centre. Triviality of the second centre for connected reductive groups
then puts the element itself in the centre. Restricting along the other
Levi inclusion gives centrality in the covering Levi.

Finally, two lifts with equal ambient images up to central factors differ
by a central element. Apply this first to a lift and its Galois conjugate,
using rationality of the original element and stability of the scheme
centre. Apply it again to the product of two lifts and the lift of the
product. These are precisely the two conditions required by `RationalLifts`.
