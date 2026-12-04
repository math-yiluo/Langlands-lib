# The kernel of the rank-one composite constant: the unramified case

The module `Langlands.Covering.KazhdanPatterson.KPRootKernelUnramified` works
over a non-archimedean local field \(F\) with an additive Haar measure \(\mu\);
no covering group appears. It evaluates the double regularized integral
\(C_1\) = `kpRootKernelConstant n χ μ 1` of `KPRootKernelReduction` when the
character \(\chi\) is trivial on the units of absolute value \(1\). It shows
that \(C_1\neq0\) when \(\chi(\varpi)\notin\{1,q,q^{-1}\}\), assuming that
\(n\neq0\) in \(F\), that \(F\) contains a primitive \(n\)-th root of unity,
and the inner and outer regularizability hypotheses `hreg` and `hG` described
below. Characters nontrivial on these units are treated by
`kpRootKernelConstant_ne_zero_of_ramified` of `KPRootKernelReduction`.

Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
§I.2, printed pp. 68–71) show that the composite of the two rank-one
intertwining operators is a multiple of the identity. The evaluation here is
not taken from the source. It is a direct computation with the regularized
integrals of `KPRegularizedIntegral` and the measure series of
`KPUnitPowerMeasure`.

## Notation

\(|\cdot|\) is `LocalField.residueNormalizedAbsoluteValue F`, written `‖x‖ₐ`
in the Lean file, and \(q\) is `LocalField.residueCardinality F`.
`kpUniformizerUnit F` is the uniformizer `LocalField.uniformizer F` as a unit
\(\varpi\), with \(|\varpi|=q^{-1}\) (`residueAbs_kpUniformizerUnit`). Fix
\(n\in\mathbb N\), \(n\neq0\), and a character
\(\chi:F^\times\to\mathbb C^\times\) with

- `hunr : ∀ y : Fˣ, ‖(y : F)‖ₐ = 1 → χ y = 1` (\(\chi\) is unramified), and
- `hX : χ (kpUniformizerUnit F) ≠ 1`.

Write \(X=\chi(\varpi)\), \(W\) = `kpUnitPowerSet F n` for the set of
\(y^n\) with \(|y|=1\), \(v_0=\mu(W)\) and \(\mu_1=\mu\{|x|=1\}\). As in
`KPRootKernelReduction`, \(\psi\) is `kpPowerValue n χ`,
\(\kappa\) = `kpRootMultiplier n χ` and \(\kappa'\) = `kpRootMultiplier n χ⁻¹`
are the multipliers, \(\Psi_r\) = `kpRootShell n χ r` is the shell function,
\(G_1\) = `kpRootKernelInner n χ μ 1` the inner integral, and \(L_\kappa\) the
regularized integral `kpRegularizedIntegral μ n κ`. For a scale \(y\), the
scale difference `kpScaleDifference n κ y f` is
\(c\mapsto f(y^nc)-\kappa(y)f(c)\), and `kpRegularizedIntegral_eq` computes
\(L_\kappa(f)\) as \((|y|^{-n}-\kappa(y))^{-1}\) times the integral of this
difference. Every computation below uses the scale \(y=\varpi\).

The statements that involve \(G_1\) carry the regularizability hypotheses of
`KPRootKernelReduction`: `hreg` (each \(t\mapsto\Phi_1(t,s)\) is
regularizable for \(\kappa\)) and `hG` (\(G_1\) is regularizable for
\(\kappa'\)). The module does not prove them.

## Values of an unramified character

- `forall_pow_eq_one_of_unramified`: `hunr` implies that \(\chi\) is trivial
  on the \(n\)-th roots of unity, the hypothesis `hχ` of
  `KPRootKernelReduction`.
- `kpPowerValue_of_residueAbs_eq_one`, `kpPowerValue_of_mem_kpUnitPowerSet`:
  on \(\{|u|=1\}\), \(\psi\) is the indicator of \(W\).
- `exists_pow_eq_of_kpPowerValue_ne_zero`: \(\psi(u)\neq0\) only if \(u\) is
  the \(n\)-th power of a unit.
- `kpRootMultiplier_kpUniformizerUnit`,
  `kpRootMultiplier_inv_kpUniformizerUnit`: \(\kappa(\varpi)=q^nX^{-1}\) and
  \(\kappa'(\varpi)=q^nX\). The corresponding scale factors are
  \(q^n(1-X^{-1})\) and \(q^n(1-X)\)
  (`kpScaleFactor_kpRootMultiplier_kpUniformizerUnit`,
  `kpScaleFactor_kpRootMultiplier_inv_kpUniformizerUnit`), both nonzero by
  `hX`.

## The shell functions

- `kpRootShell_of_lt_one_of_unramified`: for \(r<1\), \(\Psi_r\) is the
  indicator of \(W\cap\{|u-1|\le r\}\).
- `kpScaleDifference_kpRootShell_of_unramified`: for \(1\le r<q^n\),
  \(\Psi_r(\varpi^nc)-\kappa(\varpi)\Psi_r(c)=-q^nX^{-1}\mathbf 1_W(c)\).
  For \(r\ge1\), \(\Psi_r(u)=|u|^{-1}\psi(u)\) when \(r|u|\ge1\) and \(0\)
  otherwise (`kpRootShell_of_one_le`). Only \(c=y^n\) matters, and the proof
  splits on \(|y|\): for \(|y|\le q^{-1}\) both terms vanish, for \(|y|\ge q\)
  they cancel, and for \(|y|=1\) only \(-\kappa(\varpi)\Psi_r(c)\) survives.
- `kpRootShell_kpUniformizerUnit_pow_mul`: for \(r\ge q^n\),
  \(\Psi_r(\varpi^nu)=q^nX^{-1}\,\Psi_{q^{-n}r}(u)\).

The regularized shell integrals follow:

- `kpRegularizedIntegral_kpRootShell_of_lt_one_of_unramified`: for \(r<1\),
  \(L_\kappa(\Psi_r)=\mu(W\cap\{|u-1|\le r\})\). The function \(\Psi_r\) is
  integrable, so the regularized integral is the ordinary one.
- `kpRegularizedIntegral_kpRootShell_of_unramified`: for \(1\le r<q^n\),
  \(L_\kappa(\Psi_r)=v_0/(1-X)\), since
  \((q^n(1-X^{-1}))^{-1}\cdot(-q^nX^{-1}v_0)=v_0/(1-X)\).

## The inner integral

By `kpRootKernelInner_eq_shell`, \(G_1(s)=|s|^{-1}L_\kappa(\Psi_{|s|})\) for
\(s\neq0\). Hence:

- `kpRootKernelInner_of_lt_one_of_unramified`: for \(0<|s|<1\),
  \(G_1(s)=|s|^{-1}\mu(W\cap\{|u-1|\le|s|\})\).
- `kpRootKernelInner_of_unramified`: for \(1\le|s|<q^n\),
  \(G_1(s)=|s|^{-1}v_0/(1-X)\).
- `kpRootKernelInner_kpUniformizerUnit_pow_mul`: for \(|s|\ge q^n\),
  \(G_1(\varpi^ns)=q^nX\,G_1(s)\). The dilation rule
  `kpRegularizedIntegral_comp_mul` applied to \(\Psi_{|s|}\), with
  `kpRootShell_kpUniformizerUnit_pow_mul`, gives
  \(L_\kappa(\Psi_{q^{-n}|s|})=X\,L_\kappa(\Psi_{|s|})\).

## Spheres

- `measureReal_residueAbs_eq`: for \(d\neq0\),
  \(\mu\{|x|=|d|\}=|d|\,\mu_1\), by `measure_preimage_mul_left`.
- `measurableSet_residueAbs_eq`, `measure_residueAbs_eq_ne_top`.
- `sum_indicator_residueAbs_eq`: the function
  \(e(s)=\sum_{m<n}q^{-m}\mathbf 1[|s|=q^m]\) equals \(|s|^{-1}\) on
  \(1\le|s|<q^n\) and \(0\) elsewhere, since \(|s|\) is an integral power of
  \(q\).
- `integral_sum_indicator_residueAbs_eq`: \(\int e\,d\mu=n\,\mu_1\).
- `residueAbsBall_inv_eq_insert`: \(\{|s|\le q^{-1}\}\) is the union of
  \(\{0\}\) and the spheres \(\{|s|=q^{-(i+1)}\}\), \(i\ge0\).

## The constant

Let \(g\) be the restriction of \(G_1\) to the ball \(\{|s|\le q^{-1}\}\)
(extended by \(0\)).

- `kpScaleDifference_kpRootKernelInner_of_unramified`: for every \(s\),
  \[
  G_1(\varpi^ns)-\kappa'(\varpi)G_1(s)
    =g(\varpi^ns)-q^nX\,g(s)-\frac{q^nX\,v_0}{1-X}\,e(s).
  \]
  For \(|s|\le q^{-1}\) both sides are \(G_1(\varpi^ns)-q^nXG_1(s)\). Since
  \(|s|<1\) forces \(|s|\le q^{-1}\), the other values of \(s\) have
  \(|s|\ge1\), so \(g(s)=0\). For \(1\le|s|<q^n\),
  \(\varpi^ns\) lies in the ball and the formula for \(G_1(s)\) gives the
  last term. For \(|s|\ge q^n\), \(\varpi^ns\) is outside the ball, \(e(s)=0\),
  and the left side vanishes by homogeneity.
- `integral_indicator_kpRootKernelInner_of_unramified`: if \(F\) contains a
  primitive \(n\)-th root of unity \(\zeta\) (`hζ : IsPrimitiveRoot ζ n`),
  \[
  \int g\,d\mu=\frac{n\,q\,v_0}{(q-1)^2}\,\mu_1 .
  \]
  On the sphere \(\{|s|=q^{-(i+1)}\}\), of measure \(q^{-(i+1)}\mu_1\), the
  function \(G_1\) is the constant
  \(q^{i+1}\mu(W\cap\{|u-1|\le q^{-(i+1)}\})\), so the sphere contributes
  \(\mu(W\cap\{|u-1|\le q^{-(i+1)}\})\,\mu_1\). The point \(0\) is
  \(\mu\)-null, \(G_1\) is integrable on the compact ball because it is
  continuous (a consequence of `hG`), and countable additivity
  (`hasSum_integral_iUnion`) with `hasSum_measureReal_kpUnitPowerSet_inter`
  of `KPUnitPowerMeasure` sums the contributions.
- `kpRootKernelConstant_of_unramified`: under `hunr`, `hX`, `hζ`, `hreg` and
  `hG`,
  \[
  C_1=\mu_1\,n\,v_0\,\frac{(q-X)(1-qX)}{(q-1)^2(1-X)^2}.
  \]
  The regularized integral is \((q^n(1-X))^{-1}\) times the integral of the
  scale difference above. Since \(\int g(\varpi^ns)\,d\mu(s)=q^n\int g\,d\mu\),
  this gives
  \[
  C_1=\int g\,d\mu-\frac{X\,v_0}{(1-X)^2}\,n\,\mu_1
     =n\,v_0\,\mu_1\Bigl(\frac{q}{(q-1)^2}-\frac{X}{(1-X)^2}\Bigr),
  \]
  and \(q(1-X)^2-X(q-1)^2=(q-X)(1-qX)\). Equivalently, the fraction is
  \(q^2(1-q^{-1}X)(1-q^{-1}X^{-1})/\bigl((q-1)^2(1-X)(1-X^{-1})\bigr)\).
- `kpRootKernelConstant_ne_zero_of_unramified`: under `hunr`, `hX`, `hζ`,
  `hreg` and `hG`, if moreover \(n\neq0\) in \(F\), \(X\neq q\) and
  \(X\neq q^{-1}\), then \(C_1\neq0\). Here
  \(\mu_1>0\), and \(v_0>0\) by `measureReal_kpUnitPowerSet_pos`, which needs
  \(n\neq0\) in \(F\).
