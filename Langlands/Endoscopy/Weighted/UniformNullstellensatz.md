# A valuation bound from the Nullstellensatz

Let \(F\) be a valued field and \(S\) a set of polynomials over \(F\)
in finitely many variables. Suppose that \(S\) has no common zero over
an algebraic closure of \(F\). Then `uniform_nullstellensatz` supplies
\(a\in F^\times\), with \(|a|\le 1\), such that for **every** valued
extension \(K/F\) and every integral tuple \(x\) over \(K\),
\[
  \exists p\in S,\quad |p(x)|\ge |a|.
\]
Here the comparisons use the valuation relation, with no real-valued
normalization. In Lean the extensions are in the same universe as \(F\).

This estimate is useful for excluding approximate solutions to the equations
of commuting perturbations when the residue field varies. The proof uses
the algebraic Nullstellensatz in Mathlib to put \(1\) in the ideal generated
by \(S\). The following estimates explain the uniformity.

* On integral tuples the value of a polynomial is bounded by the value of a
  ground-field constant of absolute value at least one. Induct on constants,
  sums and products by a single variable.
* For each \(p\) in the ideal, `IdealEstimate` bounds \(|p(x)|\) strictly
  by \(|c b|\) whenever \(|b|>0\) strictly bounds all generator values.
  Induct on the ideal span, using the previous estimate for arbitrary
  polynomial multipliers and the ultrametric inequality for sums. The
  constant \(c\) lies in \(F\) and \(|c|\ge 1\).

Apply the second estimate to \(p=1\) with \(b=a=c^{-1}\). Strict bounds
for every generator would give \(|1|<|1|\).
