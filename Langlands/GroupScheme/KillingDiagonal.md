# Diagonalization and positive inertia of the Killing form

`positiveInertiaIndex_of_diagonal` computes the supremum in
`positiveInertiaIndex` for an orthogonal basis and a field embedding into
$\mathbb R$. Expand the bilinear form in the basis. Its value on a vector
is the sum of the squares of the coordinates weighted by the diagonal.

The span of basis vectors with positive weight is positive definite. Its
dimension is the number of these vectors by linear independence. On any
positive definite subspace, projection to the positive coordinates is
injective, since a vector with only nonpositive weights in its support has
nonpositive value. This bounds the dimension of every such subspace and
shows that the displayed span attains the supremum. Zero weights are allowed.

`exists_killingDiagonal` uses symmetry of the trace form and orthogonal
diagonalization in characteristic zero. `IsKillingDiagonal.index` specializes
the count to this form. A group isomorphism transports the basis by a Lie
algebra equivalence, which preserves the Killing form. Under field extension,
first extend the basis in the tensor product. The trace form commutes with
this extension. The Lie equivalences `Lie.kernelScalarExtensionLieEquiv` and
`Lie.kernelBaseChangeLieEquiv` then identify this tensor product with the Lie
algebra of the base-changed group. Thus the diagonal entries are just the
images of the original entries. These results allow the use of a single
global diagonal in a comparison at all places.
