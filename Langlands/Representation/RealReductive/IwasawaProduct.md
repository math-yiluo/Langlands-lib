# Global Iwasawa multiplication

`exists_iwasawaAN_mul_compact` proves that every element of the unit-group
realization of \(G\) belongs to \(ANK\), as required for the Iwasawa
decomposition in Wallach, *Real Reductive Groups I* (1988),
Theorem 2.1.8(2).

The Lie algebra complement from `IwasawaLieAlgebra` gives local two-factor
exponential coordinates for \(\mathfrak a+\mathfrak n\) and \(\mathfrak k\).
Exponentials of the first subspace are in \(AN\). Indeed, the Lie algebra of
the closed subgroup \(AN\) is a subspace and contains \(\mathfrak a\) and
\(\mathfrak n\), since both exponentiate into their respective factors.
Thus the product \(ANK\) contains a relative neighborhood of the identity.
Left translations by \(AN\) and right translations by \(K\) make the
product relatively open. It is also closed because \(AN\) is closed and
\(K\) is compact.

For each \(X\in\mathfrak g\), the preimage of this product along the path
\(t\mapsto\exp(tX)\) is clopen in \(\mathbb R\) and contains zero.
Connectedness of \(\mathbb R\) puts \(\exp X\) in the product. Applying the
Cartan decomposition to \(g^{-1}\) writes \(g\) as an exponential followed
by an element of \(K\), so right \(K\)-stability proves coverage.

`bijective_iwasawaMap` uses \(AN\cap K=\{1\}\) and \(A\cap N=\{1\}\) for
uniqueness of the three subgroup factors. The exponential bijections
\(\mathfrak a\to A\) and \(\mathfrak n\to N\) give the specified coordinates.
