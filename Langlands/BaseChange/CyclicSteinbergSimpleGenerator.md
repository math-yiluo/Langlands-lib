# A simple generator in the localized Weyl basis

`Langlands.BaseChange.CyclicSteinbergSimpleGeneratorStatement` gives the
quadratic and right sign identities for the matrix obtained by specializing
Waldspurger V.3(2). The coordinate set is finite and the tuple \(\chi\) takes
pairwise distinct values in a field. For distinct coordinates \(i,j\), the
transposition \(s=(i\,j)\) acts by left translation on Weyl indices. The
matrix `swapMatrix` is this action \(S\). Its column \(t\) has entry \(1\) at
row \(st\).

The diagonal matrix \(D\) has entries given by `simpleCoefficient`.

\[
d(t)=\frac{\chi(t^{-1}i)-q\chi(t^{-1}j)}
           {\chi(t^{-1}i)-\chi(t^{-1}j)} .
\]

`simpleGenerator` is \(T=(1+S)D-1\). In
`simpleCoefficient_add_swap`, replacing \(t\) by \(st\) exchanges the two
coordinates. Injectivity makes both differences nonzero. Clearing the
denominators gives \(d(t)+d(st)=q+1\).

The matrix proof uses \(S^2=1\) and \(DS=SD'\), where \(D'\) has entries
\(d(st)\). Thus \((1+S)S=1+S\) and \(D+D'=(q+1)1\). Distributing
\((1+S)D(1+S)\) gives \((q+1)(1+S)\), so
\((q1-T)(1+S)=0\). Right multiplication by \(D\) gives the quadratic
relation \((q1-T)(T+1)=0\). For \(q\ne0\), scaling by \(q^{-1}\) and
distributing gives \((1-q^{-1}T)S=-(1-q^{-1}T)\), the rank-one
identity in the calculation on the finite Hecke sign line in V.4(3).

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires : un lemme fondamental*, *Canadian Journal of Mathematics* **43**
(1991), V.2, quadratic relation (printed p. 866), V.3(2) (p. 868), and
proof of V.4(3) (pp. 869–870). [Article](https://doi.org/10.4153/CJM-1991-049-5)
