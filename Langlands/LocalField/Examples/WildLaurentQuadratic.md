# A quadratic extension of the two-element Laurent-series field

Over the existing local field \(F=\mathbb F_2((X))\), `Extension` is the
quadratic algebra with basis \(1,\omega\) and relation
\(\omega^2+X\omega+X=0\). For \(a+b\omega\) the norm expression is
\(a^2-Xab+Xb^2\). If both coordinates are nonzero, the two outside terms
have orders \(2\operatorname{ord}(a)\) and \(1+2\operatorname{ord}(b)\).
Their smaller order is strictly less than the order of the middle term.
`ord_quadraticNorm` proves this formula for the order of the norm, including
zero coordinates. A root \(r\) in the base field would make \(-r+\omega\)
have zero norm despite its second coordinate having order zero. Thus the
algebra is a field, with the spectral local-field structures for finite
extensions. Its `conjugation` is Mathlib's quadratic conjugation, and its
actual field norm is the coordinate norm by the determinant formula.

The coordinate norm of the generator \(\omega\) is \(X\) (`norm_omega`). For
the spectral norm on the extension, `norm_sq_eq` proves
\(\lVert z\rVert^2=\lVert N(z)\rVert\), where the base field carries the
normed structure `LocalGalois.localNormedField` used by the spectral norm.
The proof writes \(N(z)\) as \(z\,\bar z\), uses that the spectral norm
extends the base norm and is invariant under the conjugation, and uses
multiplicativity of the spectral norm. Comparing base norms is comparing
orders in reverse, so the order formula for the norm gives:

- `norm_le_one_iff`: \(\lVert a+b\omega\rVert\le 1\) exactly when
  \(\operatorname{ord}(a)\ge 0\) and \(\operatorname{ord}(b)\ge 0\);
- `norm_eq_one_iff`: \(\lVert a+b\omega\rVert=1\) exactly when
  \(\operatorname{ord}(a)=0\) and \(\operatorname{ord}(b)\ge 0\).

For such a unit, `two_le_ord_norm_sub_one` proves
\(\operatorname{ord}(N(a+b\omega)-1)\ge 2\), that is
\(N(\mathcal O_E^\times)\subseteq 1+X^2\mathcal O_F\). The residue field is
\(\mathbb F_2\), where \(s(s-1)=0\) for every \(s\). Applied to \(a\), which
is not in the maximal ideal, this puts \(a-1\) in the maximal ideal; applied
to \(b\) it puts \(b(b-a)=b(b-1)-b(a-1)\) there. Since \(2=0\) in \(F\),
\(N(a+b\omega)-1=(a-1)^2+Xb(b-a)\), and both terms have order at least 2.
In contrast \(N(\omega)=X\) has order one.

This construction is an equal-characteristic variant of the field step in
[the ramified unitary example](../../../notes/renard/v53-subalgebra-finiteness-counterexample.md)
for the finite-generation Lemma in David Renard, *Représentations des groupes
réductifs p-adiques*, 9 July 2026 French edition, V.5.3, printed pp. 124–125 /
PDF pp. 130–131. The equation for \(\omega\) takes the same form as the shifted
quadratic equation for \(1-\zeta_8\) in that example. The valuation comparison
uses the order of the Laurent variable supplied by `LaurentNormalization`.
