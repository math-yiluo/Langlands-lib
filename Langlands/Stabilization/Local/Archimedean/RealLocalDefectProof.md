# Local cuspidal representatives of the real defect

`realLocalDefect` proves [RealLocalDefectStatement](RealLocalDefect.md) in
`Langlands.Stabilization.Local.Archimedean`. The argument follows
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.8.2, pp. 1112–1116. It uses the input classes `C.Q` and proves the
orbital identity on the regular component generators.

## Signed extension on one chart

Write $I_f$ and $J_f$ for `T.ordinary f` and `T.endoscopic f` in the
coordinates $X\mapsto\exp(X)\eta$. The difference $g_f=J_f-I_f$ is smooth
on $B_2\cap T.\mathrm{reg}$ by subtraction, where $B_r$ denotes the open
ball about zero of radius $r$. The local proof `extend` uses all three
statements in the hypotheses.

* Apply the first part of [RealEpsilonCenterStatement](RealEpsilonCenter.md)
  to `T.Equations act`. The larger Levi terms cancel, giving (6) on this
  domain, $g_{zf}=\partial_{\mathrm{hc}(z)}g_f$.
* `Arrangement.Growth` supplies the finite expansion
  $P=\sum_i U_i\,\mathrm{hc}(z_i)$ and the discriminant estimate (5) on
  $\overline B_1\cap T.\mathrm{reg}$, with an exponent for each symbol
  independent of the input. Apply
  [DefectDerivativeBoundStatement](DefectDerivativeBound.md) to the entire
  family $f\mapsto g_f$, using these data, the regular cut and (6). For
  each $P$ and $f$ this bounds $\lvert\partial_P g_f\rvert$ on
  $B_1\cap T.\mathrm{reg}$ by a constant that may depend on both.
* At each specified simple real wall, `Arrangement.Jumps` gives the two
  jump formulas, the open sets and limiting directions, smoothness of
  the modified functions and equality of the larger Levi terms in each
  Cartan. Apply [RealJumpCancellationStatement](RealJumpCancellation.md)
  with $I_f$ first and $J_f$ second. For every symbol $P$ the two limits
  of $\partial_P g_f$ in (9) exist and agree.

Together with `OffWalls`, the signed extension where all outside roots
are nonzero, these facts meet the hypotheses of `Arrangement.Patching`.
This analytic criterion gives (3). On some open neighbourhood of zero a
smooth function agrees with $\Delta_\eta g_f$ on the regular domain,
where $\Delta_\eta$ is the product of signs in `Arrangement.delta`.

## From a torus family to one class

Fix $f$, a component and a semisimple point $\eta$ in it. Take the given
atlas and set $g_i=J_{i,f}-I_{i,f}$ in chart $i$. For a move from $(i,X)$
to $(j,Y)$ with factor $c$, the two covariance laws give
$$
 g_j(Y)=cJ_{i,f}(X)-cI_{i,f}(X)=c\,g_i(X).
$$
This proves (1). At any regular point of a nonelliptic chart,
`Torus.Descent` writes the difference as
$\sum_k d_k J_k(f)-\sum_k d_k I_k(f)$. The given proper-group equalities
$J_k(f)=I_k(f)$ identify the sums term by term, proving (2).
For every elliptic chart `extend` supplies (3).

The sufficiency direction of the Bouaziz–Shelstad characterization is the
hypothesis `Atlas.Reconstruction`. Applied to (1)–(3), it gives a single
class $q$, compact in every component and cuspidal, and a neighbourhood
$V_i$ of zero in each chart on which its regular orbital values equal
$g_i$. Choose these $V_i$ before applying `Atlas.Covers`. This gives one
open neighbourhood $U$ of $\eta$ for all regular generators $\delta$ whose
orbital support meets the twisted saturation of $U$.

For any such $\delta$ and any transfer presentation $d$ of it, coverage
provides $i$, a regular $X\in V_i$ in the chart domain and a common factor
$c$ for all three evaluations. Thus
$$
 \operatorname{eval}_\delta(q)=c\,g_i(X)
 =cJ_{i,f}(X)-cI_{i,f}(X)=D.\mathrm{defect}(d)(f).
$$
The last equality evaluates the sum and difference of linear forms in
`RealKData.defect`. This proves `Locus.LocalRepresentatives`. Both $q$
and $U$ may depend on $f$ and the chosen point.
