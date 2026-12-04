# Picard rank equality on the geometric fibre

`CurvePicardGeometricEqualityStatement` states the sharp torsion criterion used
for a geometrically reduced, geometrically connected proper scheme of dimension one
over a field.
For a prime invertible in the field, suppose the Picard torsion rank of the reduction
is at least the sum of its arithmetic genus and geometric genus. After extension
to the algebraic closure, each point is smooth or multicross.

Here the reduction is the closed subscheme cut out by the nilradical, a prime
\(\ell\) is invertible in the field, and the torsion is the \(\ell\)-torsion of the
Picard group, a vector space over \(\mathbb Z/\ell\mathbb Z\). The arithmetic genus
is the first structure-sheaf cohomology dimension and the geometric genus uses the
normalization of the reduced geometric curve, as in `CurvePicardTorsionBoundStatement`.
A point is smooth when the map of local rings over the base is formally smooth, and
multicross when its complete local ring is a wedge of at least two formal discs.

The statement combines invariance of these genera with Picard injection under
field extension and the sharp rank criterion over an algebraically closed field.
This is how the Stacks Project applies the criterion to the special fibre in the
proofs of semistable reduction in genus one and at least two.

The sources are the Stacks Project, *Algebraic Curves*, version `ed88ff78`,
literature ID `stacks-project-ed88ff78-algebraic-curves`, SHA-256
`c4e3d4c0fc533a3d46ce07c1bd6ec49f03e02c131da30ed275ada4bc9f82c030`,
Proposition 17.3 (tag 0C20, pp. 37–38) and Lemmas 18.1 and 18.6 (tags 0CE1 and
0CE6, pp. 38–40), and the Stacks Project, *Semistable Reduction*, version
`ed88ff78`, literature ID `stacks-project-ed88ff78-semistable-reduction`, SHA-256
`4e0302b02650015a5dae9fb1abb49656feb41326a66294098daecc736ea87b0c`, Sections 16
and 17 (tags 0CEG and 0CEI, pp. 55–58).
