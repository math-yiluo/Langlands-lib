# Weyl transport of a star character

Let \(H\) be a subgroup of the adelic Kazhdan–Patterson cover containing the
power-center preimage \(M\), and let \(\chi\) be a star character of \(H\) extending
\(\omega\) on \(M\). Assume the local covers are topological groups. For the rational lift
\(a=\sigma(P_w)\) of the permutation
matrix of \(w\), `KPStarWeylCharacterStatement` asserts that \(aHa^{-1}\) contains
\(M\) and has a star character extending
`kpEisensteinWeylCharacter D c σ hσ w ω`. Its value at \(aha^{-1}\) equals \(\chi(h)\).

`exists_kpStarWeylCharacter` assumes the local covers are topological groups and their
lifted levels are open at almost every place. It uses
`isConjugateCharacter_iff_kpEisensteinWeylCharacter` to restrict inverse conjugation
to \(M\). The character on the conjugate subgroup is the composite of \(\chi\) with
inverse conjugation. This map is continuous because it is given by left and right
multiplication by fixed elements in the adelic cover. On a rational diagonal
lift it agrees with the lift of the diagonal whose entries are permuted by \(w\),
so the new character is trivial on the rational diagonal lifts in the conjugate
subgroup.

This is a consequence of the star-character and Weyl-character definitions.
Kazhdan and Patterson use the rationally trivial extension in the torus average
and the Weyl-conjugate inducing character in the intertwining integral
(*Metaplectic forms*, 1984, §II.1, pp. 109–110). The argument here verifies their
compatibility via the conjugation equivalence used in `kpSectionWeylQuotient`.
