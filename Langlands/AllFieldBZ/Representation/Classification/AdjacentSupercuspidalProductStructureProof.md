# Length and Jacquet factors of adjacent supercuspidal products

`Langlands.AllFieldBZ.Classification.adjacentSupercuspidalProductStructure`
proves `AdjacentSupercuspidalProductStructureStatement` for every
`F : LocalFieldPackage` and `T : F.TopologicalData`. For positive rank \(r\),
write \(P=A\times B\) for normalized induction from the ordered \((r,r)\)
Levi, \(J\) for the normalized Jacquet functor at that Levi, and
\(X=A\otimes B\) and \(Y=B\otimes A\) for its ordered external tensors.
The argument treats both \(B\simeq |\det| A\) and \(A\simeq |\det| B\).

The associated Jacquet filtration of \(J(P)\) has two steps. The only
associated standard Levi shape is the original \((r,r)\) shape, and the
two minimal conjugating permutations fix and swap the blocks. The
geometric graded modules are equivalent to \(X\) and \(Y\) and are
irreducible by the cuspidal tensor theorem. An equivalence of the tensors
would give an equivalence of their first factors by external tensor
subquotient detection. The nonperiodicity of the real determinant twist
then contradicts adjacency.

The proof measures an invariant subspace \(S\) of \(P\) by the length of
\(J(S)\). Minimal Jacquet detection gives a nonzero quasicuspidal
Jacquet module for each nonzero step quotient. The nonassociated
subquotient theorem forces this detection to occur at the original
Levi. Exactness then makes the measure strictly increase under strict
inclusion. It takes the values zero at the zero subspace and two at
\(P\), so any nonzero proper \(S\) gives covering steps in
\(0\subset S\subset P\) and has \(J(S)\) of length one. Additivity of
length by exactness gives length one for \(J(P/S)\).
Evaluation of the inclusion yields a nonzero intertwining map from
\(J(S)\) to \(X\), hence an equivalence by irreducibility.

Applying \(J\) to the inclusion and quotient maps gives a second actual
filtration of \(J(P)\), with middle term the image of \(J(S)\) and graded
modules equivalent to \(J(S)\) and \(J(P/S)\). Both are simple.
The length-two Jordan–Hölder comparison with the geometric filtration
identifies \(J(P/S)\) with \(Y\). The resulting equivalences use the
normalized Jacquet functor on the actual smooth subrepresentation and
quotient.

The theorem `adjacentSupercuspidalProductReducibility` supplies
reducibility in either order, and
`BinaryProductBridge.binaryNormalizedProductFunctor_obj_eq_twoBlocks`
identifies the binary product with \(P\). Since \(P\) is nonzero and
reducible, it has a nonzero proper \(S\). The two covering steps give a
composition series of length two with irreducible subrepresentation and
quotient. If there were a second such subspace \(S'\), it would be
complementary to \(S\). The resulting equivalence \(S'\simeq P/S\) would
induce an equivalence \(X\simeq Y\) on normalized Jacquet modules,
contradicting their inequivalence.

This proves the length and Jacquet assertion of Zelevinsky,
*Induced representations of reductive p-adic groups II* (1980),
Proposition 1.11(b), printed p. 175. [Statement and source details](AdjacentSupercuspidalProductStructureStatement.md)
