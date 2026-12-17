# Proof of freeness in the exceptional degree

`Langlands.Algebra.exteriorFiltration` proves
`Langlands.Algebra.ExteriorFiltrationStatement`. Its argument expands
the filtration step in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, printed pp. 131–132, after Proposition 7.7.4.

For any ring, a section \(s\) of a linear map \(p\) gives a splitting
into \(\operatorname{im}s\) and \(\ker p\). Indeed, write \(x\) as the
sum of \(s(px)\) and \(x-s(px)\). The intersection vanishes since
\(ps=1\). In particular if \(K\) and \(M/K\) are free, projectivity
of the quotient gives a section of the quotient map. This identifies
\(M\) with a product of two free modules and proves its freeness.

Write \(Q_j=L_{j+1}/L_j\). The proof applies this extension argument
twice along the filtration.

* Starting at \(L_l=0\), ascend from \(L_j\) to \(L_{j+1}\) for \(j<k\).
  The inclusion identifies \(L_j\) with the denominator of \(Q_j\),
  so the extension argument uses freeness of \(L_j\) and of \(Q_j\).
  This gives freeness of \(L_k\).
* Starting at \(M/L_u=0\), descend from \(M/L_{j+1}\) to \(M/L_j\) for
  \(j>k\). The restriction to \(L_{j+1}\) of the quotient map onto
  \(M/L_j\) identifies its image with \(Q_j\) by the first isomorphism
  theorem. The quotient by that image is \(M/L_{j+1}\) by the third
  isomorphism theorem. Thus \(M/L_{k+1}\) is free.

Now use `Langlands.Algebra.exteriorSubquotient` on
\(L_k\subseteq L_{k+1}\subseteq M\). Both outer modules just found and
the total module are free, so the middle layer \(Q_k\) is free over the
exterior algebra. It is finite-dimensional over \(F\) as a quotient of
a subspace of \(M\). For a retract \(N\) with maps \(s,p\), the splitting
above allows `Langlands.Algebra.exteriorSummand` to give freeness of
\(\operatorname{im}s\). The section identifies \(N\) with this image.
