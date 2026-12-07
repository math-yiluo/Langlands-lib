# Pointwise approximation of averaged translated packets by finite sums of packets

Fix a number field \(F\), a block shape of \(\mathrm{GL}_n\) with blocks of
sizes \(d_j + 1\), its height vector \(H\) (`cuspidalDatumHeight d hd`) and
the central projection \(\mathrm{pr}\) (`cuspidalDatumCentreProjection d`). For
a function \(\varphi\) and a profile \(h\), the pseudo-Eisenstein packet
\(\Pi(\varphi, h)(g) = \sum_{c} h(\mathrm{pr}\,H(cg))\, \varphi(cg)\) is
`cuspidalDatumPacket d hd φ h`; the sum runs over \(c \in P(F)\backslash
\mathrm{GL}_n(F)\). For an adelic point \(a\), the increment of the projected
height is \(c_a(g) = \mathrm{pr}\,H(ga) - \mathrm{pr}\,H(g)\)
(`cuspidalDatumHeightShift d hd a`).

## Averaged sections

For a weight \(w\) on the archimedean standard compact subgroup \(K_\infty\)
and a point \(y \in \mathbb R^k\), the averaged section is
\[
  \Theta_y(x) = \int_{K_\infty} w(\kappa)\, h_0(y + c_a(x\kappa))\,
  \varphi(x\kappa a)\, d\kappa .
\]
In Lean it is `compactAveragedSection F (heightProfileWeight d hd w (fun z => h₀ (y + z)) a) φ a`.

## Statement

`AveragedPacketPointwiseApproximationStatement F d hd` makes the following
assumptions:

- \(n > 0\);
- \(\varphi\) is continuous;
- \(h_0\) is continuous with compact support;
- \(\|c_a\| \le C\) everywhere;
- \(s\) is a finite set of points and the \(\chi_y\) (\(y \in s\)) are real
  functions with compact support such that, for all \(x\) and all
  \(\|c\| \le C\),
  \[
    \Bigl|h_0(x + c) - \sum_{y \in s} \chi_y(x)\, h_0(y + c)\Bigr|
    \le \varepsilon\, \mathbf 1_{K_0}(x).
  \]

Then at every adelic matrix \(g\) whose group-scheme point has norm one,
\[
  \Bigl|\int_{K_\infty} w(\kappa)\, \Pi(\varphi, h_0)(g\kappa a)\, d\kappa
    - \sum_{y \in s} \Pi(\Theta_y, \chi_y)(g)\Bigr|
  \le \varepsilon \sum_{c} \int_{K_\infty} |w(\kappa)|\,
    \mathbf 1_{K_0}(\mathrm{pr}\,H(cg))\, |\varphi(cg\kappa a)|\, d\kappa .
\]
The right side is an extended nonnegative real. `enorm_averagedPacket_sub_le`
proves the inequality, and `averagedPacketPointwiseApproximation` the
statement.

## Proof

Let \(E_2\) be the union of \(\operatorname{tsupport} h_0 + \overline B(0, C)\)
and the supports of the \(\chi_y\), a compact set. By
`finite_cosets_cuspidalDatumCentreProjection`, only finitely many cosets \(c\)
have \(\mathrm{pr}\,H(cg) \in E_2\). By
`centreProjection_height_mul_ofInfinite_mul`,
\(\mathrm{pr}\,H(cg\kappa a) = \mathrm{pr}\,H(cg) + c_a(cg\kappa)\), since the
height is right invariant under the standard maximal compact subgroup. So for
every \(\kappa\) all other cosets contribute zero, both to the packet of
\((\varphi, h_0)\) at \(g\kappa a\) and to the packets of the
\((\Theta_y, \chi_y)\) at \(g\). The sums become finite, and they commute with
the integrals over \(K_\infty\), whose integrands are continuous. The
difference is then
\[
  \sum_{c} \int w(\kappa) \Bigl(h_0(\mathrm{pr}\,H(cg) + c_a(cg\kappa))
    - \sum_y \chi_y(\mathrm{pr}\,H(cg))\, h_0(y + c_a(cg\kappa))\Bigr)
    \varphi(cg\kappa a)\, d\kappa ,
\]
and the hypothesis bounds the bracket by \(\varepsilon\,
\mathbf 1_{K_0}(\mathrm{pr}\,H(cg))\).

The statement itself needs only the hypotheses listed above. In the intended
application more is assumed: the \(S_j\) are trivial on the split centres,
\(\varphi\) is a section of the cuspidal datum, \(w\) lies in `finiteWeights`
(its left \(K_\infty\)-translates span a finite-dimensional space), and
\(h_0\) and the \(\chi_y\) are smooth. Under these extra hypotheses each
\(\Theta_y\) is again a section by `compactAveragedHeightSection`, because the
profile \(h_0(y + \cdot)\) is smooth. Then
\(\sum_y \Pi(\Theta_y, \chi_y)\) is a finite combination of packets of the
datum. For smooth \(h_0\), suitable smooth \(\chi_y\) exist for every
\(\varepsilon > 0\), by a Lipschitz bound for \(h_0\) and a smooth partition of
unity. For \(h_0\) only continuous, uniform continuity gives continuous
\(\chi_y\) with the approximation property.
