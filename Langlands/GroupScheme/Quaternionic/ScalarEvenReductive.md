# Connected reductivity for even scalar forms

`Quaternionic.FirstKindInvolution.reductive_scalarEven_normOne` proves that
for a nondegenerate scalar quadratic form on $2m$ coordinates, $2m>0$,
over a characteristic zero field, the norm-one isometry scheme is connected
reductive. This is a consequence of the split orthogonal calculations and
the connectedness theorem for scalar norm-one isometries. In particular it
can be applied to the even groups in AGIKMS, §§1.1–1.2 and Appendix A.3,
including the binary plane.

First consider the split orthogonal group. For at least two hyperbolic pairs
use `OrthogonalMatrix.isConnectedReductive_identityComponent`. With at most
one pair, the root calculation gives the empty set since a root would require
two distinct indices. The zero weight space is therefore the whole Lie
algebra of the identity component. Its dimension equals the dimension of
the diagonal torus. The closed inclusion of that torus is an isomorphism
by `Lie.isIso_of_mono_of_dimension_eq`, giving connected reductivity here too.

For the general even form, smoothness of the full isometry group allows
base change of its identity component. Over the algebraic closure a splitting
isomorphism identifies this component with the split one. Descending gives
`reductive_scalarEven_identityComponent`. In characteristic zero affine
Cartier smoothness supplies the smoothness hypotheses, and
`CliffordSpin.connectedSpace_scalarNormOne` gives connectedness of the
determinant kernel. Its inclusion factors through the identity component
as a closed subgroup. On each test scheme the image of this factor is the
preimage of the determinant kernel under the component inclusion, hence is
normal. The theorem on connected smooth closed normal subgroups of connected
reductive groups now applies.
