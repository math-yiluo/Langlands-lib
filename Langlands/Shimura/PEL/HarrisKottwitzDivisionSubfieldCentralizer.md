# The subfield centralizer as an endomorphism algebra

For a subfield \(L\) of a division algebra \(D\) over \(K\), the action of
\(L\otimes_K D\) on \(D\) uses right multiplication by \(L\) and left
multiplication by \(D\). The module is simple because left multiplication
alone takes any nonzero vector to every vector.

An endomorphism commuting with left multiplication is right multiplication
by its value at one. Commutation with the right \(L\)-action means this value
belongs to the centralizer of \(L\) in \(D\). Conversely, right multiplication
by any element of the centralizer is an endomorphism. Composition reverses
the order of the right multipliers, giving the opposite-ring equivalence
`divisionSubfieldCentralizerEnd`. This uses the same twisted module as
`DivisionFieldEmbeddingsProof`.

The equivalence respects the embedded subfield scalars. When the original
division algebra is finite-dimensional and central, scalar extension gives
a central simple algebra over \(L\). The Artinian decomposition of its
regular module gives a matrix algebra over the opposite of the twisted
module's endomorphism algebra. Centrality descends from the matrix algebra
to its coefficient algebra. Transporting it across the right-multiplication
equivalence shows that the centralizer is central over the embedded subfield.
