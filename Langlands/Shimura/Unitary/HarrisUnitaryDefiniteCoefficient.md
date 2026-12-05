# Highest weights of the definite Harris unitary coefficient factors

The matrix model is defined for all \(n\in\mathbb N\). For \(n\geq 1\) the
distinguished factor is \(U(n-1,1)\) with maximal compact subgroup
\(U(n-1)\times U(1)\). It is noncompact for \(n\geq 2\). The other factors are
copies of \(U(n)\), and for \(n=0\) the groups are trivial.

`exists_harrisDefiniteCoefficient` applies to an irreducible complementary
type in a finite-dimensional Harris coefficient representation and an
equivariant presentation of that type as a tensor product of irreducible
definite representations. At each definite coordinate \(i\), it equips the
given group representation with an irreducible differential of highest
weight \(\kappa_i\).

Evaluation identifies the ambient coefficient space with the tensor product
of the complementary type and its multiplicity space. A coordinate along
the multiplicity space then gives an equivariant map to the complementary
type that is nonzero on the ambient highest weight vector. Separating the
\(i\)-th tensor factor and taking a second coordinate gives an intertwiner
to the definite representation that is still nonzero on that vector. Group
irreducibility implies surjectivity.

The kernel is stable under the restricted Lie action by
`IsUnitaryDifferential.lie_mem`. The construction `definiteQuotientLie`
conjugates the quotient action by the induced linear equivalence. This gives
the differential of the definite group action, as checked on matrix
coefficients lifted through the quotient map.
Its invariant subspaces are group invariant by
`IsUnitaryDifferential.group_mem`, so it is irreducible. The image of the
chosen highest weight vector satisfies the highest weight equations
restricted to matrices supported at \(i\).

This transfers the ambient coefficient weight to the compact real-place
data in Clozel's *Représentations galoisiennes associées aux représentations
automorphes autoduales de \(\mathrm{GL}(n)\)*, Publications mathématiques de
l'IHÉS 73 (1991), Lemma 3.10 and Proposition 4.11.
