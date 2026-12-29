# The real stable links

`RealStableLinksStatement` gives the stable cases of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, IX.7.1(ii), pp. 1102–1103,
IX.7.2(ii), pp. 1103–1105, and their reductions IX.7.3(1)–(2), p. 1105. Both
arguments use the principal datum as in VIII.4.1(ii). Work in the quasisplit
inner case with an ambient group $G$, a fixed Levi $m$, and the smaller
ambient groups of the stable recursion. The two parts use `RealIntegralLinkStatement`
for the ordinary formulas IX.5.13(5) and IX.5.12. The ordinary invariant forms
satisfy the defining recursion of `RealInvariantRows`, with the measure and
normalization of `RealIntegralNode`.

## Transfer hypotheses

`RealStableColumns` specifies the terms with each endoscopic parameter and
Levi separately. `StableSystem.fullWeight` adjoins the identity `none` with
weight one to the proper parameters weighted by `StableSystem.coeff`.
`RealProperFibres` supplies the index ratios, projected data and linear maps,
here used at **all** Levis. `realStableEntry` is the evaluation of the outer
stable map on the inner stable value at the projection, zero for a nonelliptic
projection. The following are hypotheses on those coordinates.

* At each elliptic projected datum the transfer of the ordinary intermediate
  output `u` is the weighted sum of the inner entries over its fibre.
* The lower sum of the outer maps on transferred inputs equals the specified
  ordinary or projected ordinary map `Q`. This encodes the principal
  identifications at the intermediate Levis.
* The identity entries are the specified terms of the stable formula.
  At each proper parameter the Levis of the child group correspond bijectively
  to the elliptic projections. The entries match term by term at the lifted
  transfer of the input.

These hypotheses provide the transfer and indexing information. They do not
assume a stable link identity at any group.

## Orbital link

For a fixed stable orbital distribution $\delta$ in the common span, take `u`
to be ordinary compact theta and `Q` to be the ordinary invariant orbital rows.
Write $P_i$ for the stable invariant evaluations on the intermediate spaces,
$\eta_i$ for stable compact theta in the indicated identity entries. With
these identifications `RealStableOrbitalLink` gives
\[
 cS^G_m(\delta,f)=\sum_i P_i(\eta_i(f)).
\]
The left side is `realStableIntegral` obtained by recursive subtraction from
the normalized ordinary compact integrals. On the kernel of stable projection,
assuming descent of the $\eta_i$ away from $m$, the sum reduces to
$P_m(\eta_m(f))$. This reads the left side of IX.7.3(1) as the stable compact
integral from IX.7.1(ii), as dictated by the distribution argument.

## Theta link

Now take `u` to be compact rational theta computed from `ψ`. The ordinary
rational maps $q_i$ have identity diagonal and satisfy IX.5.12(2) with `ψ`
and `R.φ`. Use $\pi q_i$ as the lower sums, where $\pi$ is projection to
the stable bottom space in common coordinates. `C`, `B'`, `Q` are the three
actual `StableSystem.subtract` rows for compact theta, compact rational theta
and rational theta respectively. The rational base at the top uses the compact
inclusion `R.j`. With $P_i$ now the stable rational maps and $\eta_i$ the
stable compact rational maps at the proper Levis, `RealStableThetaLink` gives
\[
 C_G(f)=Q_G(f)+\sum_{i\ne G}P_i(\eta_i(f)).
\]
The term at $G$ is separate, so the statement does not require stable descent
of $Q_G$. For $m\ne G$, identify the bottom term with $B'_G(f)$ by the
rational diagonal. Assume descent of $\eta_i$ at the interior Levis. For
$f$ in the kernel of the projection the formula becomes
$C_G(f)=B'_G(f)+Q_G(f)$, retaining both endpoint terms.
