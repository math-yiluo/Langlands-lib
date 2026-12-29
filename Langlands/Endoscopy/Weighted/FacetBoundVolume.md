# Determinants of maps between weighted filtrations

`SubsystemMotion.det_bound` is an elementary consequence of the Leibniz formula
for a determinant and the valuation axioms. It compares the volume changes on
the full Lie algebra and on invariant subspaces using the same argument.

Let \(B\) be a finite basis, with source weights \(u_a\) and target weights
\(u'_a\). Suppose the coefficient of \(B_b\) in \(f(B_a)\) has additive
valuation at least \(u_a-u'_b\). Then
\[
   \operatorname{ord}(\det f)\ \geq\ \sum_a (u_a-u'_a).
\]

In the term of `Matrix.det_apply'` for a permutation \(\sigma\), multiply
the coefficients in positions \((\sigma(a),a)\). Induction on the finite
product adds their lower bounds. Permuting the target weights preserves
their sum, so each product satisfies the claimed bound. Each sign has
valuation zero, and `AddValuation.map_le_sum` preserves this common lower
bound when the terms are added. This also covers zero determinants.
