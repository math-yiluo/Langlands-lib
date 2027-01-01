# Opposition for a maximal face inside a standard Levi

`RationalPointFamily.RationalNestedOppositionStatement` states two
compatibilities for connected reductive groups over nonarchimedean local
fields. Choose a maximal split torus and a generic cocharacter, and use the
canonical relative Coxeter system $c$. For a standard subset $K$, use the
intrinsic simple roots of the standard Levi scheme at $K$ and their
canonical Coxeter system $d$. Take a maximal proper subset $J$ of those
roots and write $I$ for its ambient index `innerFaceIndex`.

Write $A_c$ and $A_d$ for `associatedSubset` in the two systems, and $e$
for `associatedFaceEmbedding` at $K$. Complements are taken in the respective
sets of simple roots. The asserted index identity in removed-root notation is

$$ \operatorname{face}_e(A_d(J)^c) = A_c(I)^c. $$

Let $n,m$ be ambient normalizer lifts of `longestRep` at $K,I$, respectively,
and let $l$ be an intrinsic lift for $J$. With $b_K$ the point identification
`leviRationalPointHomeomorph` followed by inclusion, the second assertion is

$$ b_K(l)\,n\,m^{-1}\in M_I. $$

It is a membership assertion on actual rational points for all such lifts.

## Origin

The module `Langlands.Representation.Aubert.General.FaceLongest` relates the
ambient representatives under refinement by
`longestRep_mul_inv_mem_of_subset`. The face embedding in
`Langlands.Representation.Aubert.General.RationalFaceRestriction` uses the
conjugation of simple labels by the coarse representative. The two displayed
conditions express the further compatibility needed when the inner comparison
uses the intrinsic longest representative. Membership in the fine Levi allows
one to use normalized parabolic covariance when comparing the translations
of sections. This file gives the statement only.
