# The kernel of the rank-one composite constant: reduction and the ramified case

The module `Langlands.Covering.KazhdanPatterson.KPRootKernelReduction` works
over a non-archimedean local field \(F\) alone; no covering group appears. It
defines a two-variable kernel and its double regularized integral. Under the
hypotheses listed in `Langlands.Covering.KazhdanPatterson.KPSimpleKernelExplicit`
(the normalized diagonal formula `hσ`, the coefficient exponent `hA`, the
coroot defect `hD`, the radical condition `hrad`, and a changed central
character), that module identifies this number with the scalar by which the
composite of the two rank-one regularized intertwining operators of a
Kazhdan–Patterson principal series acts. This module does not use those
hypotheses. It reduces this number to
radius \(1\) and shows that it is nonzero when the character is nontrivial on
the units of \(F\), assuming \(n\neq0\), that the character is trivial on the
\(n\)-th roots of unity, and the regularizability hypotheses of the inner and
outer integrals.

Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
§I.2, printed pp. 68–71) deduce from their Proposition I.2.2 that this
composite is a multiple of the identity. The kernel and the computation here
are not taken from the source: they are a direct evaluation at a fixed exponent
with the regularized integrals of `KPRegularizedIntegral`.

## Notation

\(|\cdot|\) is `LocalField.residueNormalizedAbsoluteValue F`, written `‖x‖ₐ`
in the Lean file, and \(\mu\) is an additive Haar measure on \(F\). Fix
\(n\in\mathbb N\) and a character \(\chi:F^\times\to\mathbb C^\times\). Most
results assume that \(\chi\) is trivial on the \(n\)-th roots of unity:
`hχ : ∀ y : Fˣ, y ^ n = 1 → χ y = 1`.

## Definitions

- `kpPowerValue n χ u` is the function \(\psi\) on \(F\) with
  \(\psi(y^n)=\chi(y)^{-1}\) for \(y\in F^\times\) and \(\psi(u)=0\) when \(u\)
  is not the \(n\)-th power of a unit. The value at \(y^n\) uses a chosen
  \(n\)-th root; under `hχ` it does not depend on the choice
  (`kpPowerValue_pow`).
- `kpRootMultiplier n χ y` is \(\kappa(y)=|y|^{-n}\chi(y)^{-1}\). The
  multiplier for the outer integral is `kpRootMultiplier n χ⁻¹`, which is
  \(\kappa'(y)=|y|^{-n}\chi(y)\) (`kpRootMultiplier_inv_apply`).
- `kpRootKernel n χ ρ t s` is \(\Phi_\rho(t,s)=|d|^{-1}\psi(d)\) when
  \(|t/d|\le\rho\), and \(0\) otherwise, where \(d=1+ts\). At \(d=0\) the value
  is \(0\), since \(\psi(0)=0\).
- `kpRootShell n χ r u` is \(\Psi_r(u)=|u|^{-1}\psi(u)\) when
  \(|u-1|\le r|u|\), and \(0\) otherwise.
- `kpRootKernelInner n χ μ ρ s` is the inner regularized integral
  \(G_\rho(s)=L_\kappa(t\mapsto\Phi_\rho(t,s))\).
- `kpRootKernelConstant n χ μ ρ` is the double regularized integral
  \(C_\rho=L_{\kappa'}(G_\rho)\).

Here \(L_\kappa\) is `kpRegularizedIntegral μ n κ`, defined in
`KPRegularizedIntegral`. The statements below about \(L_\kappa\) carry
regularizability hypotheses (`IsKPRegularizable`), named in each item; the
module does not prove them for the kernel.

## Values of \(\psi\) and of the multiplier

- `kpPowerValue_pow`, `kpPowerValue_pow_mul`: under `hχ`,
  \(\psi(y^n)=\chi(y)^{-1}\) and \(\psi(y^nu)=\chi(y)^{-1}\psi(u)\).
- `kpPowerValue_of_not`, `kpPowerValue_zero`, `kpPowerValue_one`.
- `kpRootMultiplier_of_residueAbs_eq_one`: \(\kappa(y)=\chi(y)^{-1}\) when
  \(|y|=1\).
- `kpScaleFactor_kpRootMultiplier`: the scale factor
  \(|y|^{-n}-\kappa(y)\) is \(|y|^{-n}(1-\chi(y)^{-1})\). It is nonzero when
  \(\chi(y)\neq1\) (`kpScaleFactor_kpRootMultiplier_ne_zero`), so a nontrivial
  \(\chi\) makes the regularized integrals for \(\kappa\) and \(\kappa'\)
  computable (`exists_kpScaleFactor_kpRootMultiplier_ne_zero`,
  `exists_kpScaleFactor_kpRootMultiplier_inv_ne_zero`).

## The kernel

- `kpRootKernel_mul_mul`: for \(a\neq0\),
  \(\Phi_{|a|}(at,a^{-1}s)=\Phi_1(t,s)\), since \(ts\) is unchanged and
  \(|at/d|\le|a|\iff|t/d|\le1\).
- `kpRootKernel_shell`: for \(s\neq0\), substituting \(t=s^{-1}(u-1)\) gives
  \(\Phi_1(s^{-1}(u-1),s)=\Psi_{|s|}(u)\).
- `kpRootKernel_zero_right`: under `hχ`, \(\Phi_1(t,0)\) is the indicator of
  the unit ball \(\{|t|\le1\}\).
- `kpRootShell_of_one_le`: for \(r\ge1\), \(|u-1|\le r|u|\iff1\le r|u|\), by
  the ultrametric inequality.
- `kpRootShell_pow_mul_of_one_le`: for \(r\ge1\) and \(|y|=1\),
  \(\Psi_r(y^nu)=\kappa(y)\Psi_r(u)\).
- `kpRootShell_of_lt_one`: for \(r<1\), \(\Psi_r(u)=\psi(u)\) on
  \(|u-1|\le r\) and \(0\) elsewhere; such \(u\) satisfy \(|u|=1\)
  (`residueAbs_eq_one_of_sub_one_lt`).

## Reduction of the double integral

- `kpRootKernel_normalize`: for \(a\neq0\), regularizability of the kernel at
  radius \(|a|\) (for every \(s\), and of \(G_{|a|}\)) gives regularizability
  at radius \(1\), and \(C_{|a|}=C_1\). By `kpRootKernel_mul_mul` and the
  dilation rule `kpRegularizedIntegral_comp_mul`,
  \(G_1(s)=|a|^{-1}G_{|a|}(a^{-1}s)\); the second dilation in the outer
  integral cancels the factor \(|a|^{-1}\).
- `kpRootKernelInner_eq_shell`: for \(n\neq0\) and \(s\neq0\), if
  \(t\mapsto\Phi_1(t,s)\) is regularizable for \(\kappa\), then
  \(G_1(s)=|s|^{-1}L_\kappa(\Psi_{|s|})\), with \(\Psi_{|s|}\) regularizable,
  by `kpRootKernel_shell`, a translation (`kpRegularizedIntegral_comp_add`)
  and a dilation.
- `measureReal_residueAbsBall_one_pos`: the unit ball has positive finite
  measure.
- `kpRootKernelInner_zero`: under `hχ`, for \(\chi\) nontrivial and
  \(t\mapsto\Phi_1(t,0)\) regularizable for \(\kappa\),
  \(G_1(0)=\mu(\{|x|\le1\})\): the integrand is integrable, so the regularized
  integral is the ordinary one (`kpRegularizedIntegral_eq_integral`).
- `exists_nonneg_integral_eq`: an integral of a function with values in
  \([0,\infty)\subset\mathbb C\) is a nonnegative real number.

## The ramified case

Suppose that some \(y_0\) with \(|y_0|=1\) has \(\chi(y_0)\neq1\).

- `kpRegularizedIntegral_kpRootShell_of_one_le`: under `hχ`, for \(r\ge1\)
  and \(\Psi_r\) regularizable for \(\kappa\), \(L_\kappa(\Psi_r)=0\). With the scale \(y_0\) in `kpRegularizedIntegral_eq`,
  the scale difference \(\Psi_r(y_0^n\,\cdot)-\kappa(y_0)\Psi_r\) vanishes
  identically by `kpRootShell_pow_mul_of_one_le`.
- `exists_nonneg_kpRegularizedIntegral_kpRootShell`: under `hχ`, for
  \(r<1\), any nontrivial \(\chi\) and \(\Psi_r\) regularizable for
  \(\kappa\), \(L_\kappa(\Psi_r)\) is a nonnegative real number.
  \(\Psi_r\) is supported in the unit ball, so the value is
  \(\int\Psi_r\,d\mu\). If some unit \(v\) with \(|v^n-1|\le r\) has
  \(\chi(v)\neq1\), multiplication by \(w=v^n\) preserves
  \(\{|u-1|\le r\}\) and multiplies \(\Psi_r\) by \(\chi(v)^{-1}\neq1\), while
  preserving \(\mu\) (`integral_comp_mul_left_abs`), so the integral is \(0\).
  Otherwise \(\Psi_r\) takes only the values \(0\) and \(1\).
- `exists_nonneg_kpRootKernelInner`: for \(n\neq0\), under `hχ` and if every
  \(t\mapsto\Phi_1(t,s)\) is regularizable for \(\kappa\) (`hreg`), each
  \(G_1(s)\) is a nonnegative real number, and \(G_1(s)=0\) when
  \(|s|\ge1\).
- `kpRootKernelConstant_ne_zero_of_ramified`: for \(n\neq0\), with `hχ`,
  `hreg` and `hG` (\(G_1\) regularizable for \(\kappa'\)), \(C_1\neq0\). The function \(G_1\) is
  continuous (being regularizable), nonnegative, supported in the unit ball, and
  \(G_1(0)=\mu(\{|x|\le1\})>0\). So \(G_1\) is integrable,
  \(C_1=\int G_1\,d\mu\), and this integral is positive
  (`Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero`).
