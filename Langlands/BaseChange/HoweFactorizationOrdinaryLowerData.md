# Common lower multiplication coordinates in Howe descent

Let \(K/F\) be a finite extension of \(p\)-adic fields, let \(E\) be an
intermediate field, and let \(\delta \in K\). Write \(Q=E(\delta)\),
\(M=E F(\delta)\), and let \(M_0\) be the compositum of \(Q\) with the
bottom intermediate field of \(K/E\). The forward \(p\)-adic isomorphism
`howeOrdinaryLowerFieldEquiv` from \(Q\) to \(M\) preserves the inclusion into
\(K\). The inclusions identify \(M_0\) with the same subfield of \(K\).

`howeFactorizationOrdinaryLowerData` chooses an integral basis of \(K/M\)
and gives its transported basis over \(M_0\). The two bases have the same
vectors. Applying the coefficient isomorphism to a multiplication matrix
in the first basis gives the matrix in the second basis.

The degree-one restriction embedding from \(M_0\) to \(Q\) applies the
inverse of the inclusion isomorphism to each matrix entry. The proof uses
the restriction matrix formula and the unique index of the degree-one
basis. Composing with coefficient transport identifies the restricted
matrix in the ordinary recurrence with the entrywise image of the
multiplication matrix over \(M\).

The comparison supplies integral coordinates for the ordinary specialization
of the recurrence in §§VII.2 and VIII.1(i).
[Waldspurger (1991), *Sur les intégrales orbitales tordues pour les groupes linéaires*](https://doi.org/10.4153/CJM-1991-049-5)
