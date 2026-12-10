# A maximal zero face of finitely many nonpositive forms

Let \(C\) be the cone defined by \(\alpha(H)\geq 0\) for a finite set of real linear forms \(\alpha\). For a nonempty finite family \(\phi_i\) of real linear forms nonpositive on \(C\), `exists_maximalZeroPolyhedralFace` chooses \(\phi_i\) and a point \(H\in C\cap\ker\phi_i\) where every inequality that can be strict on that zero face is strict.

If \(\phi_j(H)=0\), consider a direction \(T\) that preserves nonnegativity in the inequalities vanishing at \(H\) and makes at least one of them strict. The theorem gives \(\phi_j(T)<0\).

The proof chooses \(i\) maximizing the number of inequalities that can be strict on its zero face. Summing a witness for each of those inequalities gives \(H\). For sufficiently small \(t>0\), the point \(H+tT\) satisfies all the inequalities, preserves the existing strict ones, and makes at least one more strict. Nonpositivity on the cone gives \(\phi_j(T)\leq 0\). Equality would make all those inequalities strict at a point of the zero face of \(\phi_j\), contradicting the maximal count.

This is the finite-inequality argument underlying the maximal zero face in Langlands, *On the classification of irreducible representations of real algebraic groups*, Lemma 4.10. [Langlands, UBC typeset edition](https://sunsite.ubc.ca/DigitalMathArchive/Langlands/pdf/irred-ps.pdf)
