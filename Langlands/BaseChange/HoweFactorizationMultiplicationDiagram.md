# Multiplication matrices in the upper Howe coordinates

Let \(F\subseteq E\subseteq K\) be a tower of fields. A basis of \(E/F\)
and a basis of \(K/E\) determine a tower basis of \(K/F\). In arbitrary
linear coordinates on \(K\) over \(E\) and \(F\), the restriction map
first returns to the chosen \(E\)-basis, then restricts scalars in the
tower basis, and finally changes to the chosen \(F\)-coordinates.
`howeFactorizationMultiplicationDiagram` shows that this map sends
multiplication by each unit of \(K\) over \(E\) to multiplication by
the same unit over \(F\).

The proof evaluates the linear action of a multiplication matrix on
the coordinate vector of \(x\in K\). The resulting vector represents
\(ax\), where \(a\in K^\times\). Conjugating this action proves the
change-of-basis identity `multiplicationMatrix_conj_equivFun`.
`restrictionEmbeddingAtRank_eq_multiplicationMatrix` then gives the
middle step in the reindexed tower basis.

This is the upper restriction identity used to compare the two
commutant charts in the germ descent. It follows from change of basis
and the restriction of scalars used in Waldspurger's local construction.
[Waldspurger (1991), §§II.1 and VII.2](https://doi.org/10.4153/CJM-1991-049-5)
