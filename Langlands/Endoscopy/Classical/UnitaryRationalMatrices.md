# Rational coordinates of the signed unitary group

Let $E/F$ be quadratic and let $c$ be an $F$-automorphism of $E$.
`SignedUnitary.rationalEquiv` identifies the rational points of the signed
unitary scheme with `Endoscopy.QuasiSplitUnitary.groupOf c D` as topological
groups when $F$ is a nonarchimedean local field and the topological ring
$E$ has its $F$-module topology. In a tower of p-adic fields the latter
condition follows from `PadicField.padicTowerModuleTopology`.

The construction extends the rational coordinates of
`QuasiSplitUnitaryRationalMatricesProof` to the signed basis in arbitrary
dimension. It passes to affine points at $F$, then contracts the tensor
product $F\otimes_F M_D(E)$. `unitary_eq_groupOf` compares the two
conventions for the form by the conjugate transpose identity in
`UnitaryParabolic`. The coordinate embedding induces the topology since
the inverse matrix of a unitary element is its adjoint, a continuous
linear function, and tensor contraction is a linear homeomorphism.

`matrixCoordinates_naturality` computes pullbacks of general test points.
`rationalMatrixCoordinates_apply` specializes each entry on the identity
test scheme via the global-section tensor equivalence, so the formula
uses the same entries as the rational matrix equivalence.
