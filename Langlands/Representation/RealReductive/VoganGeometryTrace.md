# The determinant differential from root geometry

For a theta-stable parabolic `Q` with `Q.HasRootGeometry C μ`, the finite
set `HasRootGeometry.nilRoots` consists of the roots selected by the compact
projection of the weight. This extends the root basis calculation in
`VoganNilradicalBasis` to a parabolic specified by the root geometry
identities. It applies in particular to a compact Cartan in a zero Levi.

Choose a nonzero vector in each selected root space. Independence of Cartan
root spaces gives linear independence of these vectors, and the nilradical
identity together with the one-dimensionality of each root space gives
spanning. The selected half-sum is evaluated by restricting the finite-support
sum to `nilRoots`. When the Levi direction maps into the Cartan, its adjoint
action on this basis is diagonal with entries given by the roots. Thus
`trace_levi` gives twice the half-sum for the differential of the determinant.
For any parabolic element whose Levi projection maps into the Cartan,
subtracting the inclusion of its projection leaves a nilradical element.
The differential vanishes there by `nilDifferential_nil`, which proves
`trace_projection`.
