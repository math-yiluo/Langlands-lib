# Matrix polynomials and leading minors

For a finite family of \(n\)-by-\(n\) matrices \(g\), `subst g` acts on matrix
polynomials by \(p(x)\mapsto p(xg)\). Substituting twice gives the multiplication
law `subst_mul`. The derivation `der Z` sends \(x_{i,r,c}\) to
\(\sum_a x_{i,r,a}Z_{i,a,c}\). The formula `subst_one_add_smul` identifies it
with the linear term in the substitution by \(1+\varepsilon Z\) when
\(\varepsilon^2=0\).

Given exponents \(e_{i,m}\) in \(\mathbb N\), `hwPoly` multiplies the leading
principal minors of size \(m+1\) raised to those exponents. When \(u\) is upper
triangular, the leading block of \(xu\) is the product of the leading blocks
of \(x\) and \(u\). Taking determinants gives `subst_minor`, and multiplying
over the minors gives `subst_hwPoly`. The exponent at diagonal entry \(c\)
is `hwWeight e i c`, the sum of the \(e_{i,m}\) with \(c\le m\). The corresponding
Lie algebra formula `der_hwPoly` takes the coefficient of \(\varepsilon\) in
this character over the dual numbers.

The column weights `colWeight` grade the polynomial model. Every monomial of
a given leading minor uses each of its columns once. The elementary
derivation associated with \(E^{(i)}_{ab}\) replaces an occurrence of column
\(b\) by column \(a\), so its effect on the grading is the difference of those
column weights. These computations supply the grading used in `LieSpan`.
