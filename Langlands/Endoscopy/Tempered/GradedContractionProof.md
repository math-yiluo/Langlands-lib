# Contraction in coordinates adapted to an isotropic flag

The theorem `gradedContraction` proves `GradedContractionStatement`.

It first transports the grading by \(T\), setting \(U_i=T(W_i)\). The
spanning, independence and orthogonality assumptions on \(W\) give the
corresponding hypotheses of `gradedAxes` for \(U\). This supplies
\(k\in K\) and weights \(d\), opposite on reversed axes and zero on the
anisotropic middle, that describe the filtration in the coordinates
\(S=\rho(k)T\): a vector lies in the step of degree at least \(a\)
exactly when its \(S\)-coordinates of weight below \(a\) vanish. For
these weights the hypothesis on axis weightings puts the degree
projectors of \(d\) in \(M\) and gives \(g\in G\) with
\(\rho(k)C(g)\rho(k)^{-1}=\operatorname{diag}(p^{d_i})\).

Write \(L(z)=\rho(k)C(z)\rho(k)^{-1}\). Since \(M\) contains both
\(\rho(k)\) and its inverse \(\rho(k^{-1})\), \(L(z)\in M\) is
equivalent to \(C(z)\in M\). `GradedContraction.entries` shows that
\(z\) raises the filtration by at least \(b\) exactly when every nonzero
entry \(L(z)_{ij}\) has \(d_i\ge d_j+b\). One implication tests \(z\)
on the preimage under \(S\) of the \(j\)-th axis vector, which lies in
the step of degree \(d_j\). For the converse, in a row \(i\) with
\(d_i<a+b\) each summand \(L(z)_{ij}(Sv)_j\) of the matrix product
vanishes, by the entry condition or because \((Sv)_j=0\) when
\(d_j<a\).

`GradedContraction.action` cancels the nonzero \(j\)-th diagonal factor
to show that the action of \(g\) multiplies entry \(ij\) of \(L\) by
\(p^{d_i-d_j}\). By the entry criterion with \(b=2\), every nonzero
entry \(L(x)_{ij}\) has \(d_j<d_i\). Now `weightContraction`, applied to
\(L\), gives \(L(p^{-1}\operatorname{Ad}(g)x)\in M\), and for each
\(s\in Y\) with \(C(s)\in M\) an element \(u\in Y\) with
\(L(u-\operatorname{Ad}(g^{-1})s)\in M\) whose nonzero entries satisfy
\(d_j<d_i\). By the entry criterion with \(b=1\), \(u\) raises the
filtration by at least one, so the lifting hypothesis writes
\(u=xy-yx\) for some \(y\in Y\). Then \(u=(-y)x-x(-y)\), the order of
the bracket in the conclusion, and the membership equivalence turns the
two statements about \(L\) into the required statements about \(C\).
