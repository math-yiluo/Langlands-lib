# The span of conjugation differences and its annihilator

`Distribution.conjugationDifferenceSpan` is the pointwise span of differences
\(h-h^y\) on a topological group. The tests \(h\) can be selected by any predicate.
`Distribution.mem_conjugationDifferenceSpan_iff` detects membership by invariant
distributions. The linear inclusion of `SchwartzBruhat` into functions carries
the span in `SchwartzBruhat` to the pointwise span. A distribution belongs to the
annihilator of the former span exactly when it takes equal values on every selected
test and its conjugate. Algebraic dual separation then gives the equivalence.

This is the linear-algebra step underlying Li's use of the quotient
\(I(\widetilde G)\) and its dual in *La formule des traces pour les revêtements de
groupes réductifs connexes. II. Analyse harmonique locale*, §4.2, p. 820, and
Théorème 5.8.10, pp. 855–856. The source ID is
`li-2012-trace-formula-coverings-II` and the PDF SHA-256 is
`418999db4c10b5ef96cc03845418e334f9818555e7e64a852d7b9d23da745a61`.
