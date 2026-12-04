# The constant of the composite of the two operators of a simple reflection

Let \(\widetilde G\) be the extension of \(\mathrm{GL}_{m+1}(F)\) by a central
cocycle \(\sigma\) with values in \(\mu_n(F)\), where \(F\) is a
non-archimedean local field and \((n:F)\neq0\). Let \(P\) be a genuine
principal series datum (`KPPrincipalSeriesCharacter`) with central character
\(\omega\), and let \(g\) lie over the permutation matrix of the
transposition of positions \(k\) and \(k'=k+1\).

The results below use the following hypotheses. Each result states which
of them it needs.

- `hσ`: on pairs of diagonal matrices, \(\sigma\) is the parameter-\(c\)
  torus pairing `torusPairing H c` of a bimultiplicative
  \(H:F^\times\times F^\times\to\mu_n(F)\) (the normalized diagonal formula).
  A central cocycle need not satisfy it.
- `hA`: every element \(a\) of the coefficient group \(\mu_n(F)\) has
  \(a^n=1\).
- `hD : KPCorootSectionDefect σ (ne_of_succ hk)`: the canonical coroot lift
  at the simple root has the cocycle defect of the section.
- `hrad`: every \(a\in F^\times\) with \(H(a,b)=1\) for all \(b\) is an
  \(n\)-th power (the left radical of \(H\) consists of \(n\)-th powers).
- `hP`: the Weyl twist by \(g\) changes the central character \(\omega\).
- `hζ`: \(F\) contains a primitive \(n\)-th root of unity.

Under `hσ` and `hA`, for an additive Haar measure \(\mu\) on \(F\) (for a
Borel measurable structure on \(F\)) and under `hP`,
`Langlands.Covering.KazhdanPatterson.KPSimpleTestVector` writes the constant
\(C\) of the composite of the two regularized operators of this simple
reflection as a double regularized integral of a kernel \(\Phi_M\) on the
cover (`exists_compositeSimpleScalar_eq_kernel`).
`Langlands.Covering.KazhdanPatterson.KPRootKernelReduction` and
`Langlands.Covering.KazhdanPatterson.KPRootKernelUnramified` evaluate a
double regularized integral of a kernel on \(F\) alone. The module
`Langlands.Covering.KazhdanPatterson.KPSimpleKernelExplicit` identifies the
two kernels under `hσ`, `hA`, `hD` and `hrad`, and the two pairs of
multipliers under `hσ` and `hA`. Under `hσ`, `hA`, `hD`, `hrad`, `hP` and
`hζ`, it concludes that \(C\neq0\) if the root character \(\chi_\alpha\) is
neither trivial, nor the absolute value character, nor its inverse.

Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
§I.2, printed pp. 68–71) obtain the composite as a multiple of the identity
from their Proposition I.2.2. The explicit kernel and the case analysis here
are not taken from the source.

## Notation

\(|\cdot|\) is `LocalField.residueNormalizedAbsoluteValue F`, written `‖x‖ₐ`
in the Lean file, \(v\) is the valuation `ValuativeRel.valuation F`, and
\(q\) is `LocalField.residueCardinality F`. `kpUniformizerUnit F` is the
uniformizer \(\varpi_0\) of `LocalField.uniformizer F` as a unit, with
\(|\varpi_0|=q^{-1}\).

Under `hσ` and `hA`, the root character is
\(\chi_\alpha=\) `kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k'`,
so \(\chi_\alpha(y)=\omega\bigl(s(\operatorname{diag}(h_{kk'}(y))^n)\bigr)\),
where \(h_{kk'}(y)\) = `kpRootDiagonal k k' y` has \(y\) at \(k\) and
\(y^{-1}\) at \(k'\), and \(s\) is the section of the cover.

## Root power characters on roots of unity

- `kpRootPowerCharacter_apply_of_pow_eq_one`: let \(\sigma\) be a central
  cocycle of \(\mathrm{GL}_r(F)\) with values in a commutative group \(A\),
  satisfying the analogues of `hσ` and `hA` for \(A\). Then every root power
  character \(\omega_{ij}\) is trivial on the \(n\)-th roots of unity. For \(y^n=1\)
  the power section at \(h_{ij}(y)\) is the section over
  \(\operatorname{diag}(h_{ij}(y^n))=1\), which is the identity.

## Unramified characters

A character of \(F^\times\) is unramified here if it is trivial on the units
of absolute value \(1\).

- `eq_of_unramified`: two unramified characters that agree at \(\varpi_0\)
  are equal. Every \(y\in F^\times\) has \(|y|=q^k\) for some \(k\in\mathbb Z\)
  (`exists_residueAbs_eq_zpow`), so \(y\varpi_0^k\) has absolute value \(1\).
- `kpAbsoluteValueCharacter_of_residueAbs_eq_one`,
  `kpAbsoluteValueCharacter_kpUniformizerUnit`: the absolute value character
  `kpAbsoluteValueCharacter F` is unramified and takes the value \(q^{-1}\) at
  \(\varpi_0\).
- `eq_kpAbsoluteValueCharacter_of_unramified`,
  `eq_inv_kpAbsoluteValueCharacter_of_unramified`: an unramified character
  with value \(q^{-1}\) at \(\varpi_0\) is the absolute value character, and
  one with value \(q\) is its inverse.

## The kernel

For a unit \(\varpi\) and a level \(M\),
`P.simpleCompositeKernel hn hk hg ϖ M t s` is the kernel \(\Phi_M(t,s)\) of
`KPSimpleTestVector`. With \(d=1+ts\) it vanishes for \(d=0\). For
\(d\neq0\) the middle factor \(\tilde t=\tilde t(t,s)\)
(`kpSimpleCompositeTorus`) lies in the covered torus, and the kernel is
\(\delta^{1/2}(\tilde t)\,\omega(\tilde t)\) when \(\tilde t\) is central in
the covered torus and \(v(t/d)\le v(\varpi)^M\), and \(0\) otherwise.

- `KPPrincipalSeriesCharacter.simpleCompositeKernel_eq_kpRootKernel`: under
  `hA`, `hσ`, `hD` and `hrad`,
  \[
    \Phi_M(t,s)=\text{kpRootKernel}\;n\;\chi_\alpha\;(|\varpi|^M)\;t\;s,
  \]
  the kernel \(|d|^{-1}\psi(d)\,\mathbf 1[|t/d|\le|\varpi|^M]\) of
  `KPRootKernelReduction`, where \(\psi\) = `kpPowerValue n χα` has
  \(\psi(y^n)=\chi_\alpha(y)^{-1}\) and vanishes off the \(n\)-th powers.
  The conditions \(v(t/d)\le v(\varpi)^M\) and \(|t/d|\le|\varpi|^M\) agree
  (`valuation_le_iff_residueAbs_le`). There are three cases.
  - If \(d=0\), both sides vanish.
  - If \(d=y^n\), then \(\tilde t\) is the inverse of the power section
    \(z\) at \(h_{kk'}(y)\) (`kpSimpleCompositeTorus_eq_inv_sectionMap`, which
    uses `hD`). So \(\tilde t\) is central and
    \(\omega(\tilde t)=\chi_\alpha(y)^{-1}=\psi(d)\). Since \(\tilde t\) lies
    over \(\operatorname{diag}(h_{kk'}(d^{-1}))\),
    \(\delta^{1/2}(\tilde t)=|d|^{-1}\) (`kpTorusHalfModulus_kpRootDiagonal`).
  - If \(d\) is not an \(n\)-th power, \(\psi(d)=0\). If \(\tilde t\) were
    central, `symbol_eq_one_of_kpSimpleCompositeTorus_mem_center` would give
    \(H(d,b)=1\) for all \(b\), and `hrad` would make \(d\) an \(n\)-th power.
    So both sides vanish.

## The multipliers

- `KPPrincipalSeriesCharacter.simpleMultiplier_eq_kpRootMultiplier`: the
  multiplier `simpleMultiplier` of \(P\) is
  `kpRootMultiplier n χα`, \(\kappa(y)=|y|^{-n}\chi_\alpha(y)^{-1}\)
  (`simpleMultiplier_eq`).
- `KPPrincipalSeriesCharacter.weylTwist_simpleMultiplier_eq_kpRootMultiplier`:
  the multiplier of `P.weylTwist hg` with \(g^{-1}\) is
  `kpRootMultiplier n χα⁻¹`, \(\kappa'(y)=|y|^{-n}\chi_\alpha(y)\)
  (`weylTwist_simpleMultiplier_eq`).

## The constant is nonzero

Let \(\mu\) be an additive Haar measure on \(F\), for a Borel measurable
structure on \(F\), and write \(S_f\) for the
scalar value function `scalarValue` of a vector \(f\) of the principal series
of \(P\).

- `KPPrincipalSeriesCharacter.exists_compositeSimpleScalar_eq_ne_zero`:
  suppose `hA`, `hσ`, `hD`, `hrad`, that the Weyl twist by \(g\) changes
  \(\omega\) (`hP`), and that \(F\) contains a primitive \(n\)-th root of
  unity (`hζ`). If \(\chi_\alpha\neq1\),
  \(\chi_\alpha\neq\) `kpAbsoluteValueCharacter F` and
  \(\chi_\alpha\neq\) `(kpAbsoluteValueCharacter F)⁻¹`, then there is
  \(C\neq0\) with
  \[
    \text{compositeSimpleScalar}(f,x)=C\,S_f(x)
  \]
  for all \(f\) and \(x\).

  Choose a uniformizing element \(\varpi\)
  (`GeneralLinear.Iwasawa.exists_isUniformizingElement`).
  `exists_compositeSimpleScalar_eq_kernel` gives \(C\) and a level \(M\),
  with \(C\) the double regularized integral of \(\Phi_M\) for the
  multipliers of \(P\) and of its Weyl twist. By the two previous sections,
  \(C\) is the constant `kpRootKernelConstant n χα μ ρ` at radius
  \(\rho=|\varpi^M|\), with its regularizability hypotheses. By
  `kpRootKernel_normalize` with \(a=\varpi^M\), \(C\) equals the constant
  \(C_1\) at radius \(1\). The character \(\chi_\alpha\) is trivial on the
  \(n\)-th roots of unity by the first section. Two cases remain.
  - Some \(y_0\) with \(|y_0|=1\) has \(\chi_\alpha(y_0)\neq1\). Then
    \(C_1\neq0\) by `kpRootKernelConstant_ne_zero_of_ramified`.
  - \(\chi_\alpha\) is unramified. Put \(X=\chi_\alpha(\varpi_0)\). By
    `eq_of_unramified` and the absolute value lemmas, the three exclusions
    give \(X\neq1\), \(X\neq q\) and \(X\neq q^{-1}\). Then \(C_1\neq0\) by
    `kpRootKernelConstant_ne_zero_of_unramified`, which uses `hζ`.

In the unramified case `kpRootKernelConstant_of_unramified` gives
\(C_1=\mu_1\,n\,v_0\,(q-X)(1-qX)/\bigl((q-1)^2(1-X)^2\bigr)\) in the notation
of `KPRootKernelUnramified`. As a function of \(X\neq1\) this expression
vanishes exactly at \(X=q\) and \(X=q^{-1}\), the values of the two excluded
characters.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), 35–142, §I.2.
