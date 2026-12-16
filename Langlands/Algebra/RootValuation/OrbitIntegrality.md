# Integral specialization of a finite family of series

The local closedness problem in Goresky–Kottwitz–MacPherson,
*Codimensions of root valuation strata*, Theorem 8.2.2(1), p. 19,
concerns the image of a twisted Cartan stratum in the quotient.
The statements here are auxiliary algebra for a valuative approach to
that problem. They are derived independently of the smoothness argument
in §11 of that paper. In the intended application the components of a
tuple are values of one function along a finite group orbit, so their
elementary symmetric functions are invariant. The following formulation
does not require a group action.

Let $K$ be a field, $R\subseteq K$ a valuation ring of $K$, and $I$ a
finite set. Fix a subring $A\subseteq K[[u]]^I$ containing the diagonal
copies of the elements of $R$ and of $u$. Define

$$
 A^{\mathrm{sat}}=\{b\in K[[u]]^I\mid u^n b\in A\text{ for some }n\ge 0\}.
$$

This is `parameterSaturation A`. Suppose there is an $I$-by-$I$ matrix
$B$ with rows in $A$ whose determinant has order $d$ and leading
coefficient in $R^\times$ (`UnitLeadingTerm R d B.det`). No condition
is imposed here on its higher coefficients.

* `RowReductionStatement` asserts that there is a matrix with rows in
  $A^{\mathrm{sat}}$ whose determinant has constant term in $R^\times$.
  The role of a valuation ring is that a nonzero linear relation among
  finitely many rows over $K$ can be scaled to have coefficients in $R$
  with one coefficient equal to $1$.
* `OrbitIntegralityStatement` assumes in addition `IntegralSymmetricValues R A`.
  For every $b\in A$ and every $r$, all coefficients of
  $\sum_{|S|=r}\prod_{i\in S} b_i$ must belong to $R$. The conclusion is
  that every coefficient of every individual component of each $b\in A$
  belongs to $R$.

The determinant hypothesis permits one to separate components after
dividing by the common parameter. The symmetric functions are homogeneous,
so such divisions preserve the coefficient condition whenever the resulting
tuple remains a tuple of power series.
