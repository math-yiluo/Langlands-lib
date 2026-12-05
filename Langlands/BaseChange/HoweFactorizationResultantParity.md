# The scale and residual parities of a coefficient-conjugate resultant

Let \(K/F\) be a finite extension of \(p\)-adic fields and \(E/F\) an
unramified subextension. Suppose \(\gamma=\delta y\) generates \(K/F\),
where \(y\) is a principal unit and \(\delta^N\in F^\times\) for some
\(N\) invertible in the integers of \(F\). Put \(D=F(\delta)\),
\(M=ED\), \(m=[K:E]\), and \(d=v_D(\delta)\), with normalized orders as in
`HoweFactorizationResultantScaleParity`.

The theorem `howeFactorizationResultantParity` computes the order modulo
two of the resultant of the characteristic polynomial of multiplication
by \(\gamma\) on \(K/E\) and its coefficient conjugate by a nonidentity
automorphism \(\sigma\) of \(E/F\).

- If \(\sigma\) moves an element of \(E\cap D\), the order is congruent to
  \(md\) modulo two.
- If \(\sigma\) extends to \(\sigma'\) on \(M\) fixing \(D\) and the relative
  residue degree of \(M/E\) is odd, the order is congruent to \(md\) plus
  the order in \(M\) of
  \(N_{K/M}((\sigma'\minpoly_M(y))(y))\) modulo two. The automorphism acts
  on the coefficients of the polynomial.

The exact order formula gives the scale term and, in the extending case,
the norm order of a residual evaluation \(x\) in \(K\). The scale parity
is \(md\). Transitivity gives \(N_{K/E}(x)=N_{M/E}(N_{K/M}(x))\). Comparing
residue cardinalities identifies the ratio of the absolute residue degrees
of \(M\) and \(E\) with the relative residue degree. The norm-order
formula then gives \(v_E(N_{K/E}(x))=f(M/E)v_M(N_{K/M}(x))\), which yields
the residual parity when \(f(M/E)\) is odd.

These are the order comparisons in the two cases of [Waldspurger (1991),
§VII.3(ii), equations (3)–(5), pp. 888–889](https://doi.org/10.4153/CJM-1991-049-5).
