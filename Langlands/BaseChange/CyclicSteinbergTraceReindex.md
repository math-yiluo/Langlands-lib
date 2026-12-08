# Diagonal reindexing in the cyclic Steinberg trace

`Langlands.BaseChange.CyclicSteinbergTraceReindexStatement` abstracts the
finite sum that computes one diagonal coefficient in the proof of
Waldspurger V.6. Here \(W\) is a finite group, \(L\) is a subgroup, \(w\in L\),
and \(u,a\in W\) satisfy \(uau^{-1}\in L\). In the source \(L=W_L\) is the
Levi Weyl subgroup. The set \(A\) carries a \(W\)-action, \(x\in A\), and
\(c_y\in A\) is indexed by \(y\in W\). Write \(\operatorname{ev}\) for the
specialization into a semiring.

Put \(t=wu\). The definition `diagonalCoefficient` sums
\(\operatorname{ev}((ta)^{-1}\cdot x)
\operatorname{ev}((zta)^{-1}\cdot c_y)\) over \(z\in L\) and \(y\in W\)
such that \(yzta=t\). If the specialization gives
\(\operatorname{ev}((ta)^{-1}\cdot x)=\operatorname{ev}(t^{-1}\cdot x)\), the
result is
\[
  \sum_{y\in L}\operatorname{ev}(t^{-1}\cdot x)\,
      \operatorname{ev}\bigl((t^{-1}y)\cdot c_y\bigr).
\]
The resulting expression is independent of \(a\).

`diagonalCoefficient_eq_sum_subgroup` first shows that
\(b=ta^{-1}t^{-1}\) lies in \(L\) by inverting \(uau^{-1}\) and conjugating
by \(w\). It composes inversion and left multiplication by \(b\) into an
equivalence \(e\) on \(L\). The condition \(yzta=t\) holds exactly at
\(y=e(z)\) because \(e(z)=t(zta)^{-1}\). The proof uses
`Finset.sum_eq_single` to select this term and rewrites
\((zta)^{-1}=t^{-1}e(z)\). After substituting the equality of the first
specialized coefficient, `Equiv.sum_comp` changes the index from \(z\) to
\(e(z)\). The theorem `cyclicSteinbergTraceReindex` packages this identity
for all choices of the groups, action, and coefficients.

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires : un lemme fondamental*, *Canadian Journal of Mathematics* **43** (1991),
proof of Proposition V 6, diagonal coefficient and reindexing
(printed p. 872). The formula for the diagonal coefficient uses the
group action on the localized coefficients from the preceding page.
[DOI](https://doi.org/10.4153/CJM-1991-049-5)
