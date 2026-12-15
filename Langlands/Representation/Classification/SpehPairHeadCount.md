# Multiplicity one of the Langlands head and an irreducibility criterion

`isIrreducible_of_headOccursOnce` is an abstract criterion for smooth representations of a
topological group. Let `I` have the irreducible head `L` (`IsIrreducibleHead`), and assume
that every irreducible quotient `P` of `I` occurs only once in `I`: for each surjection
`p : I ↠ P`, `P` is not a subquotient of `ker p`. If `X` is a nonzero quotient of `I` of
finite length and every irreducible subrepresentation of `X` is also a quotient of `X`, then
`X` is irreducible. The proof takes an irreducible quotient `r : X ↠ S₀`. If `r` is not
injective, its kernel is nonzero of finite length and contains an irreducible
subrepresentation `S₁`, which by hypothesis is a quotient of `X`. Both `S₀` and `S₁` are
irreducible quotients of `I`, hence isomorphic to `L`. Since `S₁ ⊂ ker r`, it is a
subquotient of `ker(I ↠ X ↠ S₀)` (`isSubquotient_kernel_comp`, `toKernel`), so `S₀` occurs
twice in `I`, against the hypothesis. So `r` is an isomorphism.

`HeadOccursOnce D` is the hypothesis for the standard module `D.induced` of a datum of
segment heads. `exists_merged_headOccursOnce` reorders any datum of segment heads, by
decreasing exponents, into a precedence-ordered datum with the same multisegment that
satisfies `HeadOccursOnce`. The count of irreducible quotients is the head-detecting count of
Tadić's Corollary A.6(ii) (`A6iiDatum`, `A6iiSegment`).

Source: M. Tadić, *Classification of unitary representations in irreducible representations
of general linear group (non-Archimedean case)*, Ann. Sci. ÉNS 19 (1986); A. V. Zelevinsky,
Ann. Sci. ÉNS 13 (1980).
