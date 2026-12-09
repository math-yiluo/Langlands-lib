# Purity for smooth proper étale cohomology

Let \(X_0\) be smooth and proper over a finite field \(k\) of cardinality \(q\),
and let \(X\) be its base change to an algebraic closure \(\Omega\). The
coefficient ring \(\mathcal O\) is a complete discrete valuation ring of
characteristic zero with finite residue field of characteristic different
from that of \(k\). Write \(K\) for its fraction field and \(\mathfrak m\) for
its maximal ideal. For a lisse reduction system \(L\) on \(X_0\), write \(S\)
for its pullback to \(X\).

## Frobenius and pointwise purity

For \(j>0\), `frobeniusOperator` acts on the system \(n\mapsto H^i(X,S_n)\).
It pulls cohomology back along the lift \(F_j\) of the \(q^j\)-power scheme
Frobenius of \(X_0\), then applies the coefficient map \(F_j^*S\to S\) from
`frobeniusCoefficient`.

The fixed \(\Omega\)-points of \(F_j\) correspond to the \(k_j\)-points of
\(X_0\), where \(k_j\subset\Omega\) is the extension of \(k\) of degree \(j\).
In an affine chart of \(X_0\), the coordinate values of a fixed point satisfy
\(a^{q^j}=a\), so they lie in \(k_j\). Conversely, these equations fix the
coordinates of each \(k_j\)-point. The absolute \(q^j\)-power Frobenius on
\(X\) factors as \(F_j\) composed with the base automorphism induced by
\(a\mapsto a^{q^j}\) on \(\Omega\). Its canonical identification on étale
inverse images leaves the inverse field automorphism in the \(F_j\)-action
on the stalk. Thus `localOperator` for the identity correspondence is the
geometric Frobenius of the \(k_j\)-point. If the closed image has degree
\(d\) over \(k\), this action is the \(j/d\)-th power of geometric Frobenius
at the closed point.

`IsPointwisePure` requires that the eigenvalues on the inverse limit of each
such stalk system, tensored with \(K\) and then extended along every embedding
\(\iota\colon K\hookrightarrow\mathbb C\), are Weil numbers of weight \(w\)
for \(q^j\). In `IsWeilNumber`, this means each eigenvalue is algebraic over
\(\mathbb Q\) and every complex conjugate has absolute value \((q^j)^{w/2}\).

## Cohomological purity

`SmoothProperLisseSystemPurityStatement` gives weight \(i+w\) for every
eigenvalue of `frobeniusOperator` on
\(K\otimes_{\mathcal O}\varprojlim_n H^i(X,S_n)\) after scalar extension
along each \(\iota\colon K\hookrightarrow\mathbb C\). Deligne's Corollaire
3.3.6 gives this weight on the image of \(H_c^i\to H^i\). Properness makes
that map an isomorphism.

`ConstantSystemPurityStatement` assumes a lisse reduction system with
\(L_n\) isomorphic to the constant sheaf \(\mathcal O/\mathfrak m^{n+1}\)
at each level. The stalk operators of these constant sheaves have weight
zero, and the cohomology eigenvalues have weight \(i\) at every coefficient
embedding. The proposition states the eigenvalue consequence of Corollaire
3.3.9 for these coefficients.

For the identity correspondence with the identity coefficient morphism,
`frobeniusOperator` is the global operator of
`FrobeniusCorrespondenceLefschetzStatement`. The same specialization uses
the stalk operators of `IsPointwisePure` at the \(k_j\)-points just
described. The trace formula equates the alternating sum of the global
traces with the sum of those stalk traces. The purity statements specify the
weights of the eigenvalues contributing to these traces.
[Frobenius correspondence trace formula](EtaleFrobeniusCorrespondenceLefschetz.md)

## Source

P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980),
137–252. Sections 1.1.1(b)–(d), printed pp. 146–147, give the coefficient
systems. Sections 1.1.7–1.1.8, printed pp. 150–151, give the Frobenius at
finite-field-valued points. Sections 1.2.1–1.2.2, printed p. 153, give the
weight convention. Corollaires 3.3.6 and 3.3.9, printed pp. 206–207, give
the cohomological purity results.
`deligne-1980-weil-ii`, SHA-256
`99d3c62a83fd9fb41af17d165e4a63d7120a7edf3c5c4a409fa50f2e64b1cd20`.
[Deligne's article](https://archive.numdam.org/articles/10.1007/BF02684780/)
