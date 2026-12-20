# Paired reduction measures at bounded rank

`RankUniformTransferStatement` separates the large-prime hypothesis
for the root data from the local condition on the isogeny. Let \(p\)
be the characteristic of the common finite residue field \(k\). Assume
that \(p>2\), that the two character ranks are at most \(N\), and that
`WaldspurgerGood N p` holds. For instance, the last condition follows
from \(p>\texttt{eventualBound}(N)\) by the root tests in
[GoodPrimeProof](GoodPrimeProof.md). For the isogeny require equality of
the two character lattices over \(\mathbb Z_p\) under rational pullback.
Thus the size bound can be fixed for a whole family of isogenies, even
when the indices in the rational character space are unbounded. Lattice
compatibility must still be checked for each isogeny at the given prime.

Take a nonstandard Levi pair with common finite action, two local fields
of residue cardinality \(|k|\), and an unramified splitting quotient over
the first. The statement gives comparison fields and `GoodAt`. For each
choice of comparison fields it gives both regular maps and `PairedMatching`,
including simultaneous lifts of labels in both directions.

Take families \(U,W\) and \(X,Y\) over the two fields, with the real
frame transported by the isogeny. Choose measures on every row of
each family so that both pairs use reduction measures and satisfy
`PairedAt` everywhere on their graphs. Write a subscript \(0\) for
the stable value with these measures. `PairedRescaling` asks for
a positive function \(a\) on the first parameter space such that
\[
  U(b)=a(b)U_0(b), \qquad W(jb)=a(b)W_0(jb)
\]
whenever the original measures are paired at \((b,jb)\) or \(b\)
is nonintegral. There is a second function for \(X,Y\) over the other
field. No relation between the original measures at different parameters
is required.

Only the last conclusion compares reduced values over different fields.
It assumes the families are unramified with the same induced diagrams
on each side and uses `WeightedFacetIndependenceStatement` for each
datum. For every matching \(b,b'\), it asserts \(U_0(b)=X_0(b')\)
and \(W_0(jb)=Y_0(j'b')\). The normalization and label conclusions
are independent of these hypotheses.

This is a derived form of the comparison by labels and stable
subtraction in Waldspurger, *Endoscopie et changement de caractéristique :
intégrales orbitales pondérées*, §§7.1 and 8.6, pp. 1809–1811 and 1816.
The choice of measures along the two graphs uses the compatibility in
Halleck-Dubé, Remark 17.7, pp. 173–174. The separation of the rank
and lattice conditions uses [ParameterPrime](ParameterPrime.md) and
the \(p\)-adic lattice comparison.
