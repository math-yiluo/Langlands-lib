# The difference lattice and fixed points of the dual torus

For an integral matrix \(S\) on a finite coordinate lattice \(X=\mathbb Z^\iota\),
`torusDifferenceLattice S` is the image \((1-S)X\). A dual point
\(d\in(\mathbb C^\times)^\iota\) is fixed under pullback by \(S\) when
\(\prod_i d_i^{S_{ij}}=d_j\) for each \(j\). The theorem
`exists_fixed_dual_point_iff_not_mem_torusDifferenceLattice` says that evaluation
at \(a\in X\) is nontrivial at some fixed dual point exactly when \(a\) has
nonzero class in \(X/(1-S)X\).

The evaluation identity in `DualTorusLattice` proves one implication. For
the converse, Mathlib's `CharacterModule.exists_character_apply_ne_zero_of_ne_zero`
separates the nonzero class of \(a\) by an additive character into
\(\mathbb Q/\mathbb Z\). The natural inclusion into \(\mathbb R/\mathbb Z\)
and the circle embedding give a multiplicative character into
\(\mathbb C^\times\). Its evaluations on the coordinate vectors give \(d\).
In the quotient, \(Sx\) and \(x\) have the same class, so \(d\) satisfies the
fixed-point equations.

The theorem `exists_fixed_dual_point_eval_eq_neg_one_iff` specializes the
criterion to an anti-invariant vector \(Sa=-a\). Its evaluations at fixed
dual points square to \(1\), so a nontrivial evaluation must be \(-1\).
This is the lattice calculation used to test the coroot classes in Shelstad,
*Orbital integrals, endoscopic groups and L-indistinguishability for real groups*
(1983), §3.7, equation (3.7.5).
