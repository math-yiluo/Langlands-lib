# Free models for geometric compactly supported cohomology after reduction

Let \(f:Y\to\operatorname{Spec} k\) be separated of finite type, with \(k\)
of positive characteristic different from \(\ell\). Write \(X=Y_{\bar k}\)
and \(a:X\to\operatorname{Spec}\bar k\). Let \(E/\mathbb Q_\ell\) be a finite
intermediate extension in \(\overline{\mathbb Q}_\ell\), with integers
\(\mathcal O_E\) and residue field \(\kappa_E\).
Let \(\Lambda\) be a field of characteristic \(\ell\) and
\(\phi:\mathcal O_E\to\Lambda\) a ring map.
`integralResidueCoefficientMap` is the induced map
\(\bar\phi:\kappa_E\to\Lambda\), with the coefficient universes of the
finite residue realization.

`GeometricCompactResidueModelStatement` assumes a bounded constructible
integral pro-étale complex \(T\) on \(X\) and a termwise free cochain complex
\(P\) over the universe-adjusted copy of \(\mathcal O_E\), representing
the integral point fibre of \(Ra_! T\). It also assumes a bounded below
étale \(\kappa_E\)-complex \(B\) with two supplied isomorphisms. The derived
residue reduction of \(T\) identifies with \(\nu_X^* B\), and the derived
extension of \(B\) along \(\bar\phi\) identifies with the pullback of a
\(\Lambda\)-sheaf \(G\) on \(Y\) placed in degree zero. The statement gives,
for each \(i\in\mathbb Z\), existence of a \(\Lambda\)-linear isomorphism
\[
H^i_c(Y_{\bar k},G) \cong H^i(\Lambda\otimes_{\mathcal O_E}P).
\]
The tensor product on the right extends scalars termwise via \(\phi\).
`finrank_geometricCompactResidueModel` gives the resulting equality of
`Module.finrank` in each degree.

The scalar map \(\bar\phi\) exists because the maximal ideal of
\(\mathcal O_E\) lies in the radical of \((\ell)\). The ring map \(\phi\)
kills \(\ell\), and its target is a field, so it kills the maximal ideal.
Surjectivity of the residue homomorphism gives the factorization.

The proof `nonempty_geometricCompactResidueModelIso` uses
`IntegralCompactResidueComparison` and `IntegralPointResidueModel` to
identify \(H^i_c(X,B)\) with the homology of the termwise reduction
\(\kappa_E\otimes_{\mathcal O_E}P\). The coefficient comparison for
étale compact support uses the same compactification on both sides.
On the extension-by-zero factor the proof takes the adjoint of the
restriction-of-scalars comparison for pullback. On the proper factor it
uses `Etale.isIso_mateEquiv_leftDerivedUpperStarEtaleSheafExtendScalarsIso_app`.
Derived sections over \(\bar k\) are equivalences for the two coefficient
fields. Their compatibility with scalar extension follows from their
compatibility with restriction and the extension–restriction adjunctions.

Scalar extension on vector spaces is exact, so it commutes with the two
degree \(i\) cohomology functors. The isomorphism for composing extensions
of scalars and the factorization of \(\phi\) identify the final termwise
complex. This comparison is derived from the residue, compactification
and coefficient change isomorphisms.
