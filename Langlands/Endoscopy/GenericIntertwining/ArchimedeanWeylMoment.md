# Determinant coefficients of a Weyl integral

Fix a parabolic pair \(P\), an integer \(j\geq 0\), and the exponent
\(\delta=4j\rho_P\). Write \(\phi\) for `nilradicalCoeffDet` and \(E\)
for the span of the left translates of \(\phi^{2j}\). These come from
`NilradicalCoefficientSpace`. The construction adapts the finite family
of multipliers in `InductionShiftOperator` to arbitrary smooth induction.

The function `momentCoeff j g` is
\(e_g(x)=(\phi(g^{-1}x)/\phi(1))^{2j}\).
The determinant is invariant under conjugation by the split subgroup,
by the left and right multiplication identity `split_left` from
`UnitaryCoinvariantShift`. The opposite radical contracts to the identity
under a positive split flow, so continuity gives \(e_g(gn)=1\) for every
element \(n\) of that radical.

For any basis \(b_i\) of \(E\) there are \(f_i\in E\) with
\(\sum_i b_i(k) f_i(k)=1\) on the maximal compact \(K\).
Indeed evaluation on \(K\) spans the dual by right covariance and
the compact times parabolic decomposition. The coefficient matrix for
\(k^{-1}\) is the transpose of that for \(k\), by trace invariance under
the positive involution. Thus \(e_k(l)=e_l(k)\) for \(k,l\in K\).
Consequently every coordinate of \(k\mapsto e_k\) is the restriction of
an element of \(E\). Taking these coordinates for \(f_i\) gives the
identity by evaluating the basis expansion at \(k\).

`momentMul` multiplies a smooth section at \(\nu+\delta\) by \(e\in E\)
to produce one at \(\nu\). This operation is equivariant for simultaneous
left translation. `momentLift` acts by the same compact multiplier in
the reverse direction using flat transport, and takes flat families to flat
families. For unitary inducing data both maps are continuous by the
compact evaluation criterion in `ArchimedeanFlatTopology`.
`sum_momentMul_momentLift` reconstructs every smooth input by the partition
on \(K\) and uniqueness of extension.

Suppose a Weyl lift has opposite representatives, and \(J_\nu,J_{\nu+\delta}\)
realize the two integrals with the same quotient measure. For every smooth
shifted input \(F\), `WeylLift.eval_momentMul` gives
\[
  J_\nu(e_{gw} F)(g)=J_{\nu+\delta}(F)(g).
\]
This follows before integration, since in each coset one can arrange
\(w^{-1}u^{-1}w\) to belong to the opposite radical of \(P\). The identity
determines this particular coefficient of the integral. It leaves the
recovery of the other coefficients open.
