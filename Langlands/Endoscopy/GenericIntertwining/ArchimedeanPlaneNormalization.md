# The complex product using one family of root bases

`SmoothModel.RootBases.outerAlong` coarsens the bases at a fine pair to
the outer pair $P$. The comparison lift goes from a refinement of $P$ to
the fine pair and has representative one. Its split inclusion, composed
with the inclusion of the outer split part in the refinement, supplies
the inclusion for `RootBases.coarsen`.

`ComplexPrincipal.ofPlanes` constructs the chamber data of a complex
principal comparison. At every outer chamber it coarsens the same fine
bases using `refinementAt`. Since coarsening preserves the set of vectors,
the outer vectors occur at every chamber and `ComplexPlanes.charts`
provides both wall coordinates there. The construction accepts a closed
principal graph. An injective continuous equivariant linear map gives such
a graph by `PrincipalGraph.ofEmbedding`, since the two coordinate maps
whose equalizer defines its graph are continuous and equivariance gives
invariance. This applies in particular to a Hilbert representation
equivalence.

`PinnedPath.complex_planes_normalized` applies this construction to
`complex_principal_normalized`. The outer and fine pinned paths have
compatible weight and lattice paths and split twists. The fine Levi has
full split center and satisfies `EvenEntries`. The hypotheses include the
representative-one comparison, fixed `ComplexPlanes` with Cartan paired
bases, unitary torus characters, and irreducible unitary outer and inner
coefficients. The outer coefficient must be equivalent to the inner
normalized induction at the specified torus exponent. The refined inner
coefficient acts on each prescribed circle by the indicated character.
The positive scalar for the complex factors equals the norm of the
nonzero additive character parameter.

Cartan pairing descends by coarsening. The resulting `NormalizedProductsAt`
gives the existence and composition law for the three normalized meromorphic
families, the imaginary nature of the translation and the three scalar
formulas at the translated parameters. `NormalizedProductsAt.specialize`
then applies to every imaginary parameter on the smooth induced space.
The theorem uses the given equivalence and planes. It does not construct
them for an arbitrary tempered representation or classical group.
