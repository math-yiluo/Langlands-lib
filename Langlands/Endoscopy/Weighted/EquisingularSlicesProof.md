# A local Levi test from the double cosets meeting the unit: proof

`Langlands.Endoscopy.Weighted.Unramified.equisingularSlices` proves
[`EquisingularSlicesStatement`](EquisingularSlices.md) as the conjunction
of `sliceInvariance`, `equisingularTest` and `equisingularDiagonal`. The
statement page gives the conventions and the source passages of
Mœglin–Waldspurger, II.1.2 and II.4.5.

Write $G$ for `R.G`, $K$ for `R.measure.K`, $\delta_0$ for `R.point`,
$\widetilde K=K\delta_0$ for `R.coset`, $M$ for `D.M`, $\iota$ for
`D.incl` and $c_g(y)=g^{-1}yg$ for `R.space.conj g y`. For $g\in G$,
$f_g$ is `D.test g`, so $f_g(x)=1_{\widetilde K}(c_g(\iota x))$ by the
field `unit`, and $[f]$ is `O.test f`. Write $I_\tau(g)$ for
`D.integrand τ g`, $v(g)$ for the weight
`twistedWeight D.Φ D.a (D.height g)`, $d$ for `D.ratio` and $\nu$ for
`D.ν`. For a double coset $b\in M\backslash G/K$, $g_b$ is its chosen
representative `b.out`. For $z\in M\backslash G$, its chosen
representative is `z.out`.

## The unit coset is stable under conjugation by K

`Ordinary.conj_mem_coset`: for $k,k'\in K$ the bitorsor axioms give
$$
c_k(k'\delta_0)=k^{-1}k'(\delta_0k)=k^{-1}k'\,\mathrm{ad}(\delta_0)(k)\,\delta_0,
$$
using the defining relation $\delta_0k=\mathrm{ad}(\delta_0)(k)\delta_0$
of `TwistedSpace.ad`. The field `normalizes` says that
$\mathrm{ad}(\delta_0)$ maps $K$ onto $K$, so the coordinate lies in $K$.
Applying this to $k^{-1}$ gives the converse (`Ordinary.conj_mem_coset_iff`).
Hence $1_{\widetilde K}(c_k y)=1_{\widetilde K}(y)$ for $k\in K$
(`Ordinary.indicator_conj`).

## Invariance of the integrand

`LeviSlices.test_mul_mul`: let $m\in M$, $g\in G$ and $k\in K$, and let
$m'$ be the element of the acting group of `O` that `groupEquiv` sends to
$m^{-1}$. By `TwistedSpace.conj_mul` and `indicator_conj`,
$$
f_{mgk}(x)=1_{\widetilde K}\big(c_k c_g c_m(\iota x)\big)
=1_{\widetilde K}\big(c_g c_m(\iota x)\big).
$$
The field `conjugation` gives $\iota(m'x)=c_m(\iota x)$, so
$f_{mgk}=f_g(m'\,\cdot\,)$. This is the pullback of $f_g$ along the action of
$m'$.

`LeviSlices.integrand_mul_mul`: the field `transforms` gives
$[f_{mgk}]=\omega_O(m')[f_g]$. The field `restrict` identifies
$\omega_O(m')$ with $\omega(m^{-1})=\omega(m)^{-1}$. Also
$\omega(mgk)=\omega(m)\omega(g)$ because $\omega$ is trivial on $K$
(`unramified`), and $v(mgk)=v(g)$ by `invariant`. Therefore
$$
I_\tau(mgk)=\omega(m)\omega(g)v(g)\,\omega(m)^{-1}\tau([f_g])=I_\tau(g).
$$
`sliceInvariance` is this identity. `integrand_eq_of_eq_mul` restates it
for $h=mgk$, and `integrand_out_mk` applies it to the representative of
the double coset of $g$, giving $I_\tau(g_b)=I_\tau(g)$ when $g\in b$
(`DoubleCoset.mk_out_eq_mul`).

## Cells in the left quotient

`LeviSlices.cell b` is the set
$S_b=\{Mg_bk: k\in K\}\subseteq M\backslash G$ whose volume appears in
`coefficient`. `coefficient_eq` restates the definition as
$\mathrm{coefficient}(b)=\nu(S_b)\,\omega(g_b)\,v(g_b)$, with $\nu(S_b)$
meaning `ν.real`.

* `mem_cell_iff`: $z\in S_b$ exactly when the double coset of `z.out`
  is $b$. If $z=Mg_bk$, then `z.out` and $g_bk$ have the same left coset,
  so `z.out` lies in $Mg_bK$. Conversely, if
  $g_b=h\,z_{\rm out}\,k$ with $h\in M$ and $k\in K$, then
  $z=Mz_{\rm out}=Mg_bk^{-1}$. So distinct cells are disjoint, and every
  $z$ lies in the cell of the double coset of `z.out`.
* `integrand_out_of_mem_cell`: on $S_b$, $I_\tau(z_{\rm out})=I_\tau(g_b)$,
  by `mem_cell_iff` and `integrand_out_mk`.
* `measurableSet_cell`: $S_b$ is the image of the compact set $K$ under
  the continuous map $k\mapsto Mg_bk$. It is compact, so it is closed in the
  Hausdorff space $M\backslash G$ (field `hausdorff`) and therefore Borel.

## The finite test

In `equisingularTest`, let $L$ be the compact set given by `D.AtClass c`.
The sets $lK=\{x: l^{-1}x\in K\}$, $l\in G$, are open and cover $L$, since
$x\in xK$. Choose a finite subcover indexed by $t\subseteq G$
(`IsCompact.elim_finite_subcover`). Let $P$ be the set of double cosets of
the elements of $t$.

Suppose $y$ satisfies the compact bound and $c_g(\iota x)\in\widetilde K$
with $\pi(x)=y$. Then $mg\in L$ for some $m\in M$, so $mg\in lK$ for
some $l\in t$, and $g=m^{-1}\,l\,(l^{-1}mg)\in MlK$. Hence the double
coset of $g$ lies in $P$.

The three conditions of `AtClass` hold for $y$ in a neighborhood of $c$.
By `Filter.Eventually.eventually_nhds`, for $y$ in a smaller neighborhood
they also hold at every point of a neighborhood $W$ of $y$. Fix such a
$y$.

* **Meeting cells.** If $b$ meets the fiber over $y$, the previous
  paragraph applied to $g_b$ gives $b\in P$ (`DoubleCoset.out_eq'`).
* **Vanishing outside $P$.** Let $\tau$ be in the local dual at $y$, and
  let the double coset of $g$ not lie in $P$. For every regular index $i$
  with $p(i)\in W$, the contrapositive of the previous paragraph shows
  that $f_g$ vanishes on $\pi^{-1}(p(i))$. The field `fiber` then gives
  $I_i([f_g])=0$, where $I_i$ is `A.eval i`. So $[f_g]$ lies in the
  vanishing subspace of `classFilter p y`, and $\tau([f_g])=0$.
* **The formula.** Put
  $t_0=d(c)\sum_{b\in P}\mathrm{coefficient}(b)\,[f_{g_b}]$. The map
  $\varphi(\tau)=r(\tau)-\tau(t_0)$ is linear, and the local dual at $y$
  lies in the span of `D.generators y`. It is therefore enough to show
  that $\varphi$ vanishes on each generator $\sigma$ (`Submodule.span_le`).
  For such $\sigma$,
  $r(\sigma)=d(y)\int I_\sigma(z_{\rm out})\,d\nu(z)$ and $d(y)=d(c)$.
  The integrand equals
  $$
  \sum_{b\in P}1_{S_b}(z)\,I_\sigma(g_b)
  $$
  pointwise. If the double coset of $z_{\rm out}$ lies in $P$, then $z$
  lies in that cell and in no other, and the value is given by
  `integrand_out_of_mem_cell`. Otherwise $z$ lies in no cell indexed by
  $P$, and $I_\sigma(z_{\rm out})=0$ by the vanishing above. Each summand
  equals the indicator of $S_b$ times the integrable function
  $z\mapsto I_\sigma(z_{\rm out})$, so it is integrable. Integrating term
  by term (`integral_finsetSum`, `integral_indicator_const`) gives
  $$
  \int I_\sigma(z_{\rm out})\,d\nu=\sum_{b\in P}\nu(S_b)\,I_\sigma(g_b)
  =\sum_{b\in P}\mathrm{coefficient}(b)\,\sigma([f_{g_b}]),
  $$
  and hence $r(\sigma)=\sigma(t_0)$.

## The diagonal germ

`eval_mem_geometricAt`: a regular evaluation $I_i$ lies in the local dual
at its own class $p(i)$. Every set of `classFilter p (p i)` contains $i$,
so $I_i$ annihilates the vanishing subspace.

In `equisingularDiagonal`, take $P$ and $t_0$ from `equisingularTest` at
$c$.

* For regular $i$ with $p(i)$ near $c$, the formula at $y=p(i)$ and
  `eval_mem_geometricAt` give $r(I_i)=I_i(t_0)$.
* The germ $g$ takes values in the local dual at $c$ (the range clause of
  `IsGerm`). The formula at $y=c$ gives $r(g I_i)=(gI_i)(t_0)$ for every
  $i$.
* The testwise clause of `IsGerm`, applied to the one test $t_0$, gives
  $(gI_i)(t_0)=I_i(t_0)$ eventually along `classFilter p c`.

Hence $r(I_i)=r(gI_i)$ eventually. The required `LeviGerms` has diagonal
$g$ and the empty type of larger Levis. Its remainder is an empty sum, so
`Expands` reduces to `IsGerm` and the identity just proved, and
`Vanishes` holds vacuously.

The proof uses no hypothesis on the topology of $Y$ beyond its being a
topological space. The `T2Space`, `LocallyCompactSpace` and
`TotallyDisconnectedSpace` assumptions of the statements are not used.
