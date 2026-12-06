# Restriction to the image in the segment diagram

Suppose the segment reversal \(L\) factors as \(E(t)D(t)\) on its regular
locus, with \(D(t)\) surjective and \(D(t)\) and \(E(t)\) constant on the
compact charts. Let \(R\) be the next normalized intertwiner and \(P\) the
normalized intertwiner for the composite permutation.
`IsImageCompositionPresentation` records the cleared identity for a
presentation of \(R\circ E\), tested by evaluation on the induced functions.

The restricted cocycle gives the cleared identity \(P=R\circ L\) for any
three restricted presentations. The theorem `restrictedImageComposition`
uses it and the surjective descent of rational families to construct a
presentation of \(R\circ E\) with the denominator of \(P\). For any
regular values of \(P\) and \(R\circ E\), the identity after
precomposition with \(D(t)\) follows from the same cleared cocycle and
analytic continuation. Equality of induced functions follows from
equality at every group argument.

The theorem `segmentDiagram_of_reversalFactorization` applies this
construction to the diagram with permutations \(w'\), \(w\), and \(\sigma\).
Surjectivity of \(D(t)\) gives the range of the reversal. Two specializations
of the restricted cocycle give \(A_3=A_2A_1\) and \(A_5=A_4A_1\) at regular
values. If \(E(t)h=A_2f\), injectivity of \(E(t)\) gives \(h=D(t)f\), so
the identity after precomposition gives \(A_\sigma h=A_4f\). In particular,
a nonzero value of \(A_4\) forces every regular value of \(A_\sigma\) at
that parameter to be nonzero. The theorem expresses the given range equality
for \(A_3\) as surjectivity onto the range of \(E\).

The construction implements the passage to the image of the reversal
in the diagram of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*,
§I.11, pp. 641–643.
