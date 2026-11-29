# Coroot commutators of the canonical lifts

Let \(h_i(x)\) be the canonical lift of the \(i\)-th simple coroot in a
central extension of the special linear group with finite kernel exponent
nonzero in the field. Its diagonal entries on the two adjacent positions
are \(x,x^{-1}\). If \(d\) is the ratio of its diagonal entries on the
positions of the \(j\)-th root, exact conjugation of root Weyl words gives
\[
h_i(x)h_j(y)h_i(x)^{-1}=h_j(dy)h_j(d)^{-1}.
\]
The commutator is the inverse of the \(j\)-th coroot multiplication
defect at \((y,d)\). For \(i<j\), the ratio \(d\) is \(x^{-1}\) when
\(j=i+1\), and is \(1\) when \(j>i+1\).

`powerCorootSymbolRelations` uses bimultiplicativity and skew symmetry
of the symbol to deduce the increasing-pair law from the same-coroot
kernel evaluation. The section in `powerBruhatKPCocycle` is the
Banks–Levy–Sepanski normalized Bruhat section. The construction applies
the kernel map to its factor cocycle, pulls back along the determinant
embedding, and applies the twist. In the arithmetic specialization the
kernel map sends same-coroot defects to the inverse Hilbert symbol.
`powerBruhatKPCocycle_apply` writes the result as the BLS determinant
pullback with the inverse Hilbert symbol times the twist of exponent \(c\).
`powerBruhatKPCocycle_diagonal` gives the corresponding Kazhdan–Patterson
torus formula under that kernel evaluation.

For the real quadratic symbol at \(c=0\), let \(P\) be the two-by-two
transposition matrix, \(g=\operatorname{diag}(P,I_2)\), and
\(h=\operatorname{diag}(I_2,P)\). The BLS block formula gives values
\(-1\) and \(1\) on \((g,h)\) and \((h,g)\), respectively. The
permutation rule printed on p. 39 of *Metaplectic forms* gives one in
both orders. A coboundary has equal values in both orders for a
commuting pair, so these values give different commutators. The
comparison with the Kazhdan–Patterson construction uses the
Hilbert-symbol pushout and determinant twist.

The normalization and formulas are in Banks, Levy, and Sepanski,
*Block-compatible metaplectic cocycles*, §§1–2 and §3, Lemma 1 and
Theorem 11, printed pp. 134–147 and 156 (PDF pp. 4–17 and 26).
Kazhdan and Patterson, *Metaplectic forms*, §0.1, printed pp. 38–43
(PDF pp. 5–10), specify the special-linear restriction, torus formula,
permutation rule, and twists.
[DOI 10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131),
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
