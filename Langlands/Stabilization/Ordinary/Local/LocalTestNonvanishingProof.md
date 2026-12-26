# Proof of nonvanishing at a prescribed point

`Langlands.Stabilization.Ordinary.Local.localTestNonvanishing` proves
`Langlands.Stabilization.Ordinary.Local.LocalTestNonvanishingStatement`
(module `Langlands.Stabilization.Ordinary.Local.LocalTestNonvanishing`).

Suppose $f$ is a test whose value $f_i(x)$ on the component $i$ is nonzero,
and let $y$ be another point of that component. The private lemmas
`finite_component` and `infinite_component` produce an element $u$ of
`LocalTestData.componentTests` for the component $i$ with $u(y)\ne0$.
Replacing the $i$-th entry of $f$ by $u$ (`Function.update`) gives a test
whose value at $y$ on the component $i$ is $u(y)$. Throughout write
$g=xy^{-1}$, so that $g\,y=x$. The point group is a topological group by
`Component.isTopologicalGroup_points`.

## Finite places

Take $u(t)=f_i(gt)$. It is locally constant, as the composite of the locally
constant $f_i$ with continuous left translation. The central elements
$\mathrm{embed}_i(z)$ commute with $g$, so
$u(\mathrm{embed}_i(z)\,t)=f_i(\mathrm{embed}_i(z)\,g\,t)
=\chi(z)^{-1}u(t)$. If a compact set $L$ supplies central representatives
for the support of $f_i$, then $g^{-1}L$ is compact and supplies them for
$u$: when $u(t)\ne0$ there is $z$ with $\mathrm{embed}_i(z)\,g\,t\in L$, and
then $\mathrm{embed}_i(z)\,t=g^{-1}(\mathrm{embed}_i(z)\,g\,t)$. Finally
$u(y)=f_i(x)\ne0$.

## Infinite places

Let $K$ be the specified compact subgroup of the component, with its Borel
structure and Haar measure $\nu$; the point group is Hausdorff by
`Component.t2Space_points`. The second conjunct of `localTestRegularity`
gives a real Lie group structure on the points for which $f_i$ is smooth
and lies in `LocalTestData.biFinite` $K$. For a continuous weight
$a\colon K\to\mathbb C$ put
$$
A(t)=\int_K a(k)\,f_i(gk^{-1}t)\,d\nu(k)
$$
(the private definition `average`).

**Choice of the weight.** The continuous function $b(k)=f_i(gk^{-1}y)$ on
$K$ has $b(1)=f_i(x)\ne0$. If $\int_K a\,b\,d\nu$ vanished for every weight
$a$ in `Langlands.CompactRepresentativeWeights.finiteWeights` (continuous
functions whose left translates span a finite dimensional space),
`Langlands.Analysis.CompactHeightAverage.eq_of_finiteWeights` would give
$b=0$. So there is such an $a$ with $A(y)\ne0$.

It remains to show that $A$ lies in `LocalTestData.componentTests`.

* *Smoothness* (private lemma `smooth_average`). Apply
  `Langlands.Geometry.Manifold.contMDiff_integral_of_dominated_invariantDerivatives`
  to the family indexed by all smooth functions $h$ on the point group, with
  integrands $\Phi_h(k,t)=a(k)\,h(gk^{-1}t)$. Each $\Phi_h(k,\cdot)$ is
  smooth. A left invariant derivative $X$ commutes with left translation
  (`groupDirectionalValue_leftTranslation`) and with multiplication by the
  constant $a(k)$ (`groupDirectionalValue_const_smul`), so
  $X\Phi_h(k,\cdot)=\Phi_{Xh}(k,\cdot)$. Each $\Phi_h$ is jointly continuous
  on $K$ times the points, which gives measurability in $k$ and a bound on
  $K\times L$ for a compact neighborhood $L$ of any point; the constant
  bound is integrable because $\nu$ is finite. Taking $h=f_i$ shows that $A$
  is smooth.
* *Two-sided $K$-finiteness* (private lemma `finite_average_left`). Let $W$
  be a finite dimensional space containing the two-sided $K$-translates of
  $f_i$, let $V\subseteq W$ be its subspace of continuous functions, and let
  $U$ be the span of the left translates of $a$, finite dimensional because
  $a$ is a finite weight. The map
  $(u,h)\mapsto\bigl(t\mapsto\int_K u(k)\,h(gk^{-1}t)\,d\nu(k)\bigr)$ is
  bilinear on $U\times V$, so the range of its lift to $U\otimes V$ is finite
  dimensional. For $\alpha,\beta\in K$, the change of variables
  $k\mapsto\alpha k$, which preserves $\nu$ by left invariance, gives
  $A(\alpha t\beta)=\int_K a(\alpha k)\,f_i(gk^{-1}t\beta)\,d\nu(k)$, the
  image of the left translate of $a$ by $\alpha^{-1}$ tensor the right
  translate $t\mapsto f_i(t\beta)$ of $f_i$.
* *Central equivariance.* Since $\mathrm{embed}_i(z)$ commutes with
  $gk^{-1}$, the equivariance of $f_i$ passes through the integral:
  $A(\mathrm{embed}_i(z)\,t)=\chi(z)^{-1}A(t)$.
* *Compact support modulo the centre.* If $A(t)\ne0$ then
  $f_i(gk^{-1}t)\ne0$ for some $k\in K$. If the compact set $L$ supplies
  central representatives for $f_i$, there is $z$ with
  $\mathrm{embed}_i(z)\,gk^{-1}t\in L$, and
  $\mathrm{embed}_i(z)\,t=(gk^{-1})^{-1}(\mathrm{embed}_i(z)\,gk^{-1}t)$.
  So the image of $K\times L$ under $(k,s)\mapsto(gk^{-1})^{-1}s$, which is
  compact, supplies central representatives for $A$.
