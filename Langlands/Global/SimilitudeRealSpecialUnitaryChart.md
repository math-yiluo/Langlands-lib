# The real special unitary exponential chart

Let \(B\) be a finite-dimensional simple rational algebra with center \(E\).
For a rational involution \(\sigma\), let \(F\) be its fixed field in \(E\).
The coefficient changes in `UnitaryPoints.tensorEquiv` present
\(\mathbb R\otimes_{\mathbb Q} B\) as the scalar extension of \(B/E\) to
\(E\otimes_F(F\otimes_{\mathbb Q}\mathbb R)\). The resulting reduced norm on
units is `realRestrictedReducedNorm`.

The subgroup `realSpecialUnitaryUnits` intersects the real unitary group of
\(\rho\) with the kernel of this reduced norm. For \(\rho=\sigma\) and for a
hermitian twist of \(\sigma\), the equations identify membership of the
underlying unit with membership in the corresponding real norm-multiplier
kernel. A hermitian twist acts on the center by the original involution, so
both tests use the same coefficient field \(F\).

`isExpLieAlgebra_realSpecialUnitaryUnits` identifies the Lie submodule with
the real scalar extension of `rationalSpecialUnitaryLie`. The coefficient
equivalence commutes with the real exponential, and `reducedNorm_exp_real`
expresses its reduced norm as the exponential of the extended reduced trace.
Skew elements exponentiate to unitary units, and zero reduced trace gives
norm one. Near zero, injectivity of `expPartialHomeomorph` recovers the skew
equation from unitarity and the trace equation from reduced norm one.
`mem_baseChange_rationalSpecialUnitaryLie_iff` then recovers membership in
the scalar-extended Lie submodule.
