# The one-variable integrals of the rank-one composite

After averaging (module
`Langlands.Covering.KazhdanPatterson.KPRankOneComposite`), the composite
of two rank-one intertwiners is a double integral over the parameters
\(t\) and \(p=1+ut\) of \(F\). The weight is
\(G_\chi(p)=|w|^n\chi(w)\) on \(p=w^{-n}\) and \(0\) off
\(F^{\times n}\) (`kpPowerClassWeight`), and the region is
\(v((p-1)/(tp))\le v(\varpi)^M\). This module evaluates both integrals
explicitly. Throughout, \(\chi\) is a character of \(F^\times\) trivial on
the \(n\)-th roots of unity, with \(n\ne0\) in \(F\).

These are the Tate-type computations behind the rank-one case of
Kazhdan–Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
Theorem I.2.6 (printed pp. 67–68, PDF pp. 34–35). There they are replaced
by a Hilbert-symbol case analysis and, for \(|n|<1\), by global methods.

## The weight

- `kpPowerClassWeight_eq`: \(G_\chi(p)=|w|^n\chi(w)\) for every \(w\) with
  \(pw^n=1\). The value does not depend on \(w\), because \(n\)-th roots
  of unity have absolute value \(1\) (`residueAbs_eq_one_of_pow_eq_one`,
  module `Langlands.Covering.KazhdanPatterson.KPUnitPowerMeasure`).
- `kpPowerClassWeight_eq_zero`: \(G_\chi=0\) off \(F^{\times n}\).
- `kpPowerClassWeight_pow_mul`: the scaling law
  \(G_\chi(c^np)=|c|^{-n}\chi(c)^{-1}G_\chi(p)\).
- `kpPowerClassWeight_pow`: \(G_\chi(y^n)=|y|^{-n}\chi(y)^{-1}\).
- `kpPowerClassWeight_mul`: \(G_\chi\) is multiplicative on
  \(F^{\times n}\).

`setIntegral_multiplicative`: character orthogonality. Let a measurable
set \(S\) of units be closed under products and inverses, and let \(\psi\)
be multiplicative on \(S\). Then \(\int_S\psi\) is \(\mu(S)\) if
\(\psi\equiv1\) on \(S\) and \(0\) otherwise. Translating by an element
\(k\in S\) with \(\psi(k)\ne1\) multiplies the integral by \(\psi(k)\).

## Regions

`kpPowerUnitSet ϖ n i` is the set \(K_i\) of \(n\)-th powers in
\(1+\varpi^i\mathcal O\). `mem_powerClassSet_one_iff`: \(p\) is an
\(n\)-th power of a unit of \(F\) exactly when \(pw^n=1\) for some
\(w\in F^\times\).

- `valuation_sub_one_div_le_iff`: the region condition at \(t\) is
  \(v(p-1)\le v(\varpi)^{j}v(p)\), where \(j=M+\operatorname{ord}t\).
- `valuation_sub_one_le_mul_iff_of_pos`: for \(j\ge1\) the condition means
  \(p\in1+\varpi^j\mathcal O\).
- `valuation_sub_one_le_mul_iff_of_nonpos`: for \(j\le0\) it means
  \(p\notin\varpi^{1-j}\mathcal O\).
- `kpPowerClassWeight_mul_ite_of_pos` and
  `kpPowerClassWeight_mul_ite_of_nonpos`: the integrand is the weight on
  \(K_j\) in the first case, and on the complement of a ball in the
  second.

## Integral values

- `integral_indicator_kpPowerUnitSet`: for \(i\ge1\),
  \(\int_{K_i}G_\chi=\mu(K_i)\) if \(G_\chi\equiv1\) on \(K_i\), and \(0\)
  otherwise (orthogonality on the group \(K_i\)).
- `integral_indicator_unitPowerSet`:
  \(\int_{\mathcal O^{\times n}}G_\chi=\mu(\mathcal O^{\times n})\) if
  \(\chi\) is unramified, and \(0\) otherwise.
- `integral_compl_uniformizerBall_sub`: the integral over
  \(\operatorname{ord}p\le k-n\) is \(\chi(\varpi)\) times the integral
  over \(\operatorname{ord}p\le k\). This is the substitution
  \(p\mapsto\varpi^{-n}p\) with the scaling law.
- `window_mul_iff`: the only multiple of \(n\) in \([k+1-n,k]\) is
  \(n\lfloor k/n\rfloor\).
- `integral_residueShell_kpPowerClassWeight`: the shell
  \(\operatorname{ord}p\in[k+1-n,k]\) contributes
  \(\chi(\varpi)^{-\lfloor k/n\rfloor}\int_{\mathcal O^{\times n}}G_\chi\).
- `sub_mul_integral_compl_uniformizerBall`: the tail identity
  \((1-\chi(\varpi))\int_{\operatorname{ord}p\le k}G_\chi=
  \chi(\varpi)^{-\lfloor k/n\rfloor}\int_{\mathcal O^{\times n}}G_\chi\),
  for an integrable tail.

## The inner value

`kpRankOneInnerValue ϖ n μF χ E T M j` is the explicit inner value at
order \(j\) of the outer parameter:

- \(E\int_{K_{M+j}}G_\chi\) if \(M+j\ge1\);
- \(T^{-\lfloor-(M+j)/n\rfloor}\mu(\mathcal O^{\times n})\) if \(M+j\le0\)
  and \(\chi\) is unramified;
- \(0\) otherwise.

`kpInverseTateFactor_mul_integral_eq_innerValue`: let \(\eta\) agree with
\(\chi\) on units and satisfy \(\|\eta(\varpi)\|<1\). Then
\(L(\eta)^{-1}\) times the \(p\)-integral at \(t\) is the inner value at
\(\operatorname{ord}t\), with \(E=L(\eta)^{-1}\) and \(T=\eta(\varpi)\).
In the ramified case the tail vanishes. `kpPowerClassWeight_congr_unit`:
characters agreeing on units have the same weight at units.

## The outer integral

`kpRankOneOuterIntegrand` is \(\Phi(t)=|t|^{-1}V(\operatorname{ord}t)\),
extended by \(0\) at \(t=0\).

- `kpRankOneOuterIntegrand_of_ne_zero`,
  `kpRankOneOuterIntegrand_eq_of_mem_residueShell`,
  `setIntegral_residueShell_kpRankOneOuterIntegrand`: on the shell
  \(\operatorname{ord}t=j\) the integral is
  \((1-|\varpi|)\mu(\mathcal O)V(j)\).
- `kpRankOneInnerValue_add_of_le` and `kpRankOneInnerValue_of_window`: in
  the tail \(V(j+n)=T\,V(j)\), and \(V\) is
  \(\mu(\mathcal O^{\times n})\) on the window \(M+j\in[1-n,0]\).
- `integral_compl_uniformizerBall_outer` and
  `sub_inv_mul_integral_compl_outer`: the scaling \(t\mapsto\varpi^nt\)
  gives \((1-T^{-1})\int_{\operatorname{ord}t\le-M}\Phi=
  n(1-|\varpi|)\mu(\mathcal O)V(-M)\).
- `integral_uniformizerBall_outer`: the ball part is the sum over the
  shells \(\operatorname{ord}t=1-M+k\), \(k\ge0\).

`kpRankOne_mul_integral_outer`: for integrable \(\Phi\), set
\(E_Q=1-T^{-1}\) if \(\chi\) is unramified and \(E_Q=1\) otherwise. Then
\[
E_Q\int_F\Phi=E_Q(1-|\varpi|)\mu(\mathcal O)\sum_{k\ge0}V(1-M+k)
 +[\chi\text{ unramified}]\;n(1-|\varpi|)\mu(\mathcal O)\,
   \mu(\mathcal O^{\times n}).
\]
