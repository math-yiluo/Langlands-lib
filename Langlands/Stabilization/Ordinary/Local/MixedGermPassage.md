# Detecting a compound form at mixed sets of places

Arthur, *A stable trace formula I. General expansions*, §6, pp. 86–87,
uses splitting and passage to regular classes for compound forms. The
following derived criterion combines the finite split expressions in
`CompoundGermDescent` with the real local representation conditions of
`KOrbitalProduct`. The latter are modelled on Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, V.1.11,
pp. 489–490, (1)–(4).

Let \(W,V\) be finite. For \(w\in W\) take an orbital quotient \(A_w\)
and a linear map \(e_w\) from a complex vector space \(D_w\) to
\(\operatorname{Dist}(A_w)\), the algebraic dual of the quotient. At each centre
\(j\in J_w\) take a filter \(N_{wj}\) on the orbital indices and a
set \(U_{wj}\) detecting the test germs there. Write \(T_{wj}\) for
`geometricAt`, the annihilator of tests vanishing as germs. Require
\[
  D_w=\sum_j e_w^{-1}(T_{wj}).
\]
These data describe the finite-place side of the criterion.

For \(v\in V\) use the induced real Levi spaces of `KOrbitalProduct`,
with finite geometric outer order on the supported ambient components
and `kEquiCharts` at every equisingular class. Write \(E_v\) for the
space `kEquiGeom` tensored with the dual Haar line. A regular tuple \(y\)
has `kMeasuredRegular` entries, each a common regular evaluation tensored
with the coordinate functional on the Haar line.

Let \(H(\delta,y)\) be multilinear in the \(D_w\) and \(E_v\) arguments.
For each tuple of centres \(c\), impose the following conditions.

* Whenever \(e_w\delta_w\in T_{w,c_w}\) for every \(w\), every one-variable
  real slice of \(H(\delta,\cdot)\) satisfies `kEquiLocal`.
* For regular \(y\), `splitGermValues` relates \(H\) to prescribed values
  \(r(y,i)\) on the product of orbital indices. Some finite expression
  \(P(\gamma)=\sum_k d_k\prod_w\gamma_w(f_{kw})\) gives both
  \(r(y,i)=P((\mathrm{ev}_{i_w})_w)\) near \(c\) in the product filter
  and \(H(\delta,y)=P((e_w\delta_w)_w)\) on all the indicated inputs.
  The expression and neighborhood may depend on \(y,c\).

`MixedGermPassageStatement` says that if for each such \(y,c\),
\(r(y,i)=0\) near \(c\) whenever every \(i_w\in U_{w,c_w}\), then
\(H=0\). Conversely, if each \(T_{wj}\) lies in the range of \(e_w\),
then \(H=0\) implies the full germ of \(r(y,\cdot)\) at every \(c\)
is zero for each regular \(y\).

The criterion leaves the construction of the weighted forms, their split
expressions, the geometric hypotheses and the regular comparison as inputs.
