# Full Jacquet module of an irreducible subrepresentation of an ordered segment

`subrepresentation_jacquet_equiv` considers an irreducible subrepresentation
\(\pi\) of the normalized product of `twistedFactors T A p`, the family
\(i\mapsto \nu^{p(i)} A\) for a permutation \(p\) and \(\nu=|\det|\).
Given `EdgeQuotientData` for that family, it identifies the normalized
equal-block Jacquet module of \(\pi\) with its inducing tensor, in order \(p\).

`associatedJacquetFiltration` gives a grade for each minimal permutation
conjugating the uniform Levi to itself. In block coordinates the indices are
all permutations \(g\) of the \(m\) blocks. The grades are simple by
`tensor_irreducible_cuspidal` and irreducibility under transport.
For a scalar character \(\omega\) of \(A\), the separating central element
acts on grade \(g\) by `segmentScalar T ω r m (g * p.symm)`.
The scalar computation and injectivity results in `SegmentFullJacquetTensorScalars`
and `SegmentFullJacquetScalars` make these eigenvalues distinct.

`exists_ne_zero_normalizedJacquet_hom` uses evaluation at the identity to
map the Jacquet module of \(\pi\) nontrivially to the inducing tensor,
whose scalar is that of the identity grade. The Jacquet map of the original
embedding is injective by `normalizedJacquetMap_exact`.

For \(g\ne 1\), choose an adjacent descent of \(g\) and write \(s\) for the
transposition at that position. The associated quotient edge has the tensor
order \(ps\). Its grade indexed by \(g'\) has the ambient scalar label of
\(g's\) since \(g'(ps)^{-1}=(g's)p^{-1}\). Edge minimality requires that
\(g'\) put the adjacent pair in increasing order. It holds for \(g'=gs\)
by the descent and fails for \(g'=s\). Thus the edge contains the label of
\(g\) and omits the identity label.

The quotient map induces a surjection on Jacquet modules by exactness.
Irreducibility makes the composite of the original embedding with the edge
quotient injective or zero, and exactness and functoriality give that
alternative on Jacquet modules. With these maps,
`CentralEigenspaceSplitting.nonempty_equiv_graded_of_sub` identifies the
Jacquet module of \(\pi\) with the identity grade as a representation.
The injective alternative would force the omitted identity label to occur
in the edge. With zero composite, surjectivity and the scalar decomposition
exclude the edge's label \(g\) from the embedded Jacquet module.
The identity grade is then identified with the original tensor using
`nonempty_transport_equiv_permuted` and the identity block permutation.
For \(m=1\) the identity grade is the sole grade.
