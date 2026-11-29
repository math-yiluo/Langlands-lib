# Braid relations for the canonical type A Weyl lifts

For separated simple roots, each signed Weyl matrix fixes the two
positions of the other root and has column units one there. Exact
conjugation of the Weyl word therefore proves commutation of the
canonical lifts.

For adjacent simple roots, let \(a,b\) be their lifts in ascending
order, and let \(z\) be the Weyl lift on the first and third positions
with parameter \(+1\). The signed matrix of \(a\) sends the root of
\(b\) to this outer root and negates its parameter. The signed matrix
of \(b\) sends the outer root to the root of \(a\), again negating the
parameter. The exact conjugation law gives
\(aba^{-1}=z\) and \(bzb^{-1}=a\), hence \(aba=bab\).
`powerSimpleWeyl_satisfiesBraidRelations` makes the reduced-word
independence theorem applicable to these actual lifts.

`powerBruhatLiftData` combines the normalized monomial lifts with the
unique upper-unipotent splitting and its overlap law. The finite-exponent
central extension itself is supplied. The construction uses the Weyl
words and the normalized section of Banks, Levy, and Sepanski,
*Block-compatible metaplectic cocycles*, §1, printed pp. 134–138
(PDF pp. 4–8), and §2, Lemmas 1–3, printed pp. 140–142
(PDF pp. 10–12).
[DOI 10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)
