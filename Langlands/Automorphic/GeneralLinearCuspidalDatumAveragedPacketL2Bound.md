# Square-mean approximation of averaged translated packets

Fix a number field \(F\) with compact adele quotient, \(n = r + 1\), and a
block shape of \(\mathrm{GL}_n\) with blocks of sizes \(d_j + 1\)
(`cuspidalDatumShape d hd`), block parabolic \(P\), centre-projected height
\(\mathrm{pr}\,H\) (`cuspidalDatumCentreProjection d`, `cuspidalDatumHeight d hd`)
and height increment \(c_a(g) = \mathrm{pr}\,H(ga) - \mathrm{pr}\,H(g)\)
(`cuspidalDatumHeightShift d hd a`). For a function \(\varphi\) on
\(\mathrm{GL}_n(\mathbb A)\) and a profile \(h\) on \(\mathbb R^k\), the packet
`cuspidalDatumPacket d hd φ h` is
\(\Pi(\varphi, h)(g) = \sum_{c \in P(F)\backslash \mathrm{GL}_n(F)}
h(\mathrm{pr}\,H(cg))\, \varphi(cg)\), and the absolute packet
`cuspidalDatumAbsolutePacket d hd φ h` is
\(|\Pi|(\varphi, h)(g) = \sum_c |h(\mathrm{pr}\,H(cg))|\, |\varphi(cg)|\), with
values in \([0, \infty]\). Let \(K_\infty\) be the archimedean standard compact
subgroup with normalized Haar measure \(d\kappa\), and \(w\) a continuous weight
on \(K_\infty\). For \(y \in \mathbb R^k\), let \(\Theta_y\) be the compact
average (`compactAveragedSection`) with weight
`heightProfileWeight d hd w (fun z => h₀ (y + z)) a`:
\[
  \Theta_y(g) = \int_{K_\infty} w(\kappa)\, h_0\bigl(y + c_a(g\kappa)\bigr)\,
  \varphi(g\kappa a)\, d\kappa .
\]
Integrals over the norm-one rational quotient
\(\mathrm{GL}_n(F)\backslash\mathrm{GL}_n(\mathbb A)^1\) are taken against
`normOneRationalQuotientHaarMeasure`, with functions evaluated at the chosen
representatives.

## Main statement

`AveragedPacketSquareMeanApproximationStatement F d hd` has the following
hypotheses:

- cuspidal realizations \(S_j\) trivial on the split centres, and a section
  \(\varphi\) of the cuspidal datum (`IsCuspidalDatumSection`);
- a continuous compactly supported profile \(h_0\), and an adelic point \(a\) of
  norm one with \(\|c_a\| \le C\);
- profiles \(\chi_y\), \(y \in s\), with compact supports, and a set \(K_0\)
  such that
  \(\|h_0(x + c) - \sum_{y \in s} \chi_y(x)\, h_0(y + c)\| \le
  \varepsilon\, 1_{K_0}(x)\) for all \(x\) and all \(\|c\| \le C\);
- a continuous \(h_1\) with \(|h_1(x + c)| \ge 1\) for \(x \in K_0\) and
  \(\|c\| \le C\);
- \(X\), the canonical \(L^2\) class (`IsCanonicalGeneralLinearFormClass`) of a
  continuous rational-invariant function with values
  \(\int w(\kappa)\, \Pi(\varphi, h_0)(g\kappa a)\, d\kappa\);
- for \(y \in s\), \(v_y\), the canonical class of a continuous
  rational-invariant function with values \(\Pi(\Theta_y, \chi_y)(g)\).

The conclusion is
\[
  \Bigl\|X - \sum_{y \in s} v_y\Bigr\|^2 \le \varepsilon^2\, \|w\|^2
  \int_{\mathrm{GL}_n(F)\backslash\mathrm{GL}_n(\mathbb A)^1}
  |\Pi|(\varphi, h_1)(q)^2\, dq ,
\]
in \([0, \infty]\), where \(\|w\|\) is the sup norm.
`enorm_sq_averagedPacket_sub_le` proves it, and
`averagedPacketSquareMeanApproximation` restates it as the statement.

## Auxiliary results

- `Langlands.Automorphic.CuspidalAdmissible.sq_lintegral_le`: for a probability measure,
  \((\int f)^2 \le \int f^2\) for measurable \(f \ge 0\). This is Hölder's
  inequality with exponents \(2, 2\) against the constant \(1\)
  (`ENNReal.lintegral_mul_le_Lp_mul_Lq`).
- `exists_smooth_hasCompactSupport_one_le`: every compact subset of
  \(\mathbb R^k\) carries a smooth compactly supported complex function of
  modulus at least \(1\) on it. It is a smooth bump (`ContDiffBump`) equal to
  \(1\) on a ball containing the set.
- `symm_ofInfinite_mem_normOneSubgroup`: archimedean points of \(K_\infty\)
  have norm one. They lie in the compact subgroup \(K\)
  (`isCompact_standardCompact`), and compact subgroups lie in the norm-one
  subgroup (`compactSubgroup_le_normOneSubgroup`).
- `evaluate_sub_sum`: evaluation of continuous rational-invariant functions is
  additive.
- `cuspidalDatumAbsolutePacket_rational_mul`: if \(\varphi\) is left invariant
  under \(P(F)\), then \(|\Pi|(\varphi, h)(tg) = |\Pi|(\varphi, h)(g)\) for
  \(t \in \mathrm{GL}_n(F)\). Right multiplication by \(t\) permutes the cosets
  \(P(F)\backslash \mathrm{GL}_n(F)\); the representative of \(P(F)\,ct\) is
  \(p\,ct\) with \(p \in P(F)\), and the summand at \(p\,ct\) equals the summand
  at \(ct\) by `cuspidalDatumCentreProjection_height_rational_mul` and the
  invariance of \(\varphi\).
- `lowerSemicontinuous_cuspidalDatumAbsolutePacket`: for continuous
  \(\varphi\), \(h\) and \(\psi\), the function \(y \mapsto
  |\Pi|(\varphi, h)(\psi(y))\) is lower semicontinuous, as a sum of continuous
  functions with values in \([0, \infty)\) (`lowerSemicontinuous_tsum`). It is
  therefore measurable.

## Proof of the main statement

\(X - \sum_y v_y\) is the canonical class of the corresponding difference of
functions (`IsCanonicalGeneralLinearFormClass.sub`,
`IsCanonicalGeneralLinearFormClass.sum`). By
`enorm_sq_eq_lintegral_of_isCanonicalGeneralLinearFormClass`, its squared norm
is the integral of the squared modulus of that difference over the norm-one
quotient.

At a representative \(g\) of norm one, `enorm_averagedPacket_sub_le` bounds
the difference by \(\varepsilon M(g)\), where
\[
  M(g) = \sum_c \int_{K_\infty} |w(\kappa)|\,
  1_{K_0}\bigl(\mathrm{pr}\,H(cg)\bigr)\, |\varphi(cg\kappa a)|\, d\kappa .
\]
Since \(\mathrm{pr}\,H(cg\kappa a) = \mathrm{pr}\,H(cg) + c_a(cg\kappa)\)
(`centreProjection_height_mul_ofInfinite_mul`) and \(\|c_a\| \le C\), the
indicator is at most \(|h_1(\mathrm{pr}\,H(cg\kappa a))|\). Together with
\(|w(\kappa)| \le \|w\|\) and the exchange of the countable sum with the
integral (`lintegral_tsum`), this gives
\(M(g) \le \|w\| \int |\Pi|(\varphi, h_1)(g\kappa a)\, d\kappa\). Then
`Langlands.Automorphic.CuspidalAdmissible.sq_lintegral_le` gives
\(M(g)^2 \le \|w\|^2 \int |\Pi|(\varphi, h_1)(g\kappa a)^2\, d\kappa\).

Integrate over the quotient and exchange the two integrals with
`LeftCosetSpace.lintegral_comp_out_lintegral_swap`. The integrand is jointly
measurable by lower semicontinuity. It is left invariant under the rational
points of the norm-one group: these are rational matrices
(`adelicEquiv_rationalSubgroupEquiv`), and
`cuspidalDatumAbsolutePacket_rational_mul` applies because sections are left
invariant under \(P(F)\) (`IsCuspidalDatumSection.rational_parabolic_mul`).

For each \(\kappa\), the point \(\kappa a\) has norm one. The Haar measure of
the norm-one group is right invariant (`adelicHaarUnimodularity`), so right
translation by \(\kappa a\) preserves the quotient measure
(`measurePreserving_rightTranslate_normOneRationalQuotientHaarMeasure`), and
`LeftCosetSpace.lintegral_comp_out_mul_right` removes the translation. The
inner integral is then independent of \(\kappa\), and \(d\kappa\) has total
mass \(1\).

When \(h_1\) is moreover smooth with compact support, the right side is
\(\varepsilon^2\) times a finite quantity:
`lintegral_cuspidalDatumAbsolutePacket_sq_lt_top` shows that
\(\int |\Pi|(\varphi, h_1)^2 < \infty\). This quantity depends on \(\varphi\),
\(w\) and \(h_1\), and not on \(\varepsilon\) or on the profiles \(\chi_y\).
