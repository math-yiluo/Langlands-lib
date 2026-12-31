# Descent of coefficients in valuation bounds

`Chart.HasTamePresentation` in `FacetToralApartment` describes a
filtration by finitely many linear forms with shifted valuation bounds.
The forms take values in the tame field on vectors fixed by its fixing
subgroup. This gives a linear descent argument in the study of toral
descent. The argument works at any rational depth.

## Eliminating a column

Let \(E\) be a subfield of \(K\), with an additive valuation
\(\nu:K\to\mathbb R\cup\{\infty\}\), and let \(J\) be finite.
For \(x\in K^J\) and \(j\in J\), `TameCoefficients.eliminate x j`
is the \(K\)-linear map
\[
P(y)=y-\frac{y_j}{x_j}x .
\]
When \(x_j\ne0\) this projects along \(x\) onto the hyperplane
with zero \(j\)-th coordinate. With the field convention for division
by zero the map is the identity when \(x_j=0\). It preserves \(E^J\)
whenever \(x\in E^J\).

For \(x\ne0\) and a given \(y\), `exists_pivot` chooses a row \(j\)
**maximizing** \(\nu(y_j/x_j)\) among the rows with \(x_j\ne0\).
Then \(\nu((y_j/x_j)x_k)\ge\nu(y_k)\) for every \(k\), including
the rows with \(x_k=0\). The ultrametric inequality gives
\(\nu(P(y)_k)\ge\nu(y_k)\). This also handles a zero ratio at the
chosen row.

## Descending a solution

Suppose \(H,X_i\in E^J\) for \(i\) in a finite set \(s\), and
\(Y=H+\sum_{i\in s}c_iX_i\) satisfies \(\nu(Y_k)\ge q_k\) for all
rows. `exists_coefficients` finds coefficients in \(E\) satisfying
the same bounds. It inducts on \(s\). A zero column can be dropped.
Otherwise, for the removed column \(x=X_i\), choose the projection
above using \(y=Y\). The projected problem has the solution \(P(Y)\)
and no longer uses \(c_i\) since \(P(x)=0\). The induction hypothesis
supplies coefficients in \(E\) for the other columns. Write \(Z\) for
the translate of their combination before projection. Restoring the
coefficient \(-Z_j/x_j\in E\) gives precisely the feasible vector
\(P(Z)\). The empty set uses zero coefficients.

`Chart.HasTamePresentation.exists_tame_coefficients` applies this
lemma after mapping \(H\) and the \(X_i\) through the family of
presentation forms. It assumes that \(H\) and the \(X_i\) for
\(i\in s\) are fixed by the fixing subgroup of the tame field.
If \(H+\sum_{i\in s}c_iX_i\) satisfies the depth bound over the
separable closure, the same bound holds for some coefficients in the
tame field. The proof only uses the finiteness of the forms, their
values on fixed vectors and the description of the bound.
