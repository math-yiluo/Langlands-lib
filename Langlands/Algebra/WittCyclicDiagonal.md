# The cyclic diagonal calculation for Witt sums

Take \(p\) universal Witt vectors over the polynomial ring in variables
\(X_{r,j}\), where \(r\in\mathbb Z/p\mathbb Z\) and \(j\) is the
Witt coordinate. Form their sum in the Witt ring. In characteristic
\(p\), any rotation-invariant linear evaluation of coordinate \(n+1\)
of this sum is the same as evaluation of \(\prod_r X_{r,n}\).

On the diagonal, all rows are equal and the sum becomes multiplication
by \(p\). The identity \(FV=p\) on Witt vectors gives diagonal
coordinate \(X_n^p\). To recover the rotation-invariant evaluation
from the diagonal, decompose the monomial support into orbits. Each
nonfixed orbit contributes zero to an invariant sum in characteristic
\(p\). In a fixed monomial the rows of exponents are identical, so
diagonal specialization multiplies that common row of exponents by
\(p\). It is injective on the fixed monomials. Consequently an invariant
polynomial with zero diagonal has zero value under any such evaluation.

This is the cyclic diagonal coefficient calculation used for
Verschiebung on Witt coordinates in Jean-Marc Fontaine,
*Groupes p-divisibles sur les corps locaux*, Astérisque 47–48 (1977),
Chapter I, §7.6 and Chapter II, §4.3.
