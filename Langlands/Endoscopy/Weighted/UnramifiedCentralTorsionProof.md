# Integral central torsion over the maximal unramified extension: proof

This module proves `unramifiedCentralTorsion : UnramifiedCentralTorsionStatement`, the
statement of `Langlands.Endoscopy.Weighted.UnramifiedCentralTorsion`: for a connected reductive
group $G$ over a nonarchimedean local field $F$ of characteristic zero with a reductive integral
model $\mathcal G$, a central point $z$ of $G(F^{\rm sep})$ with $z^r=1$ for some $r>0$ prime to
the residue characteristic $p$ lies in $\mathcal G(\mathcal O_{F^{\rm nr}})$, viewed inside
$G(F^{\rm sep})$ through `unramifiedUnit`. Here $F^{\rm nr}$ is `inertiaFixedField F`, the fixed
field of inertia in the separable closure. The mathematical argument is the one sketched in
Waldspurger, *L'endoscopie tordue n'est pas si tordue*, §5.6 (1): the center lies in a maximal
torus split over $\mathcal O_{F^{\rm nr}}$, and the coordinates of $z$ there are $r$-th roots of
unity, which are units of $\mathcal O_{F^{\rm nr}}$ because $p\nmid r$.

## Auxiliary results

- `mem_center_carrier_of_mem_center`: let $K/k$ be a field extension with $K$ infinite and $H$
  connected reductive over $k$. A point of the abstract center of the group $H(K)$ lies in the
  scheme-theoretic center `center H` on the test scheme $\operatorname{Spec} K$. The point is moved
  to a rational point of the base change $H_K$ (`baseChangeCoeffEquiv`), which is connected
  reductive (`connectedReductiveFieldExtensionStatement`). Over the infinite field $K$ the abstract
  center of $H_K(K)$ equals the $K$-points of the scheme-theoretic center
  (`infiniteFieldCenterComparison`), and the center commutes with base change
  (`center_baseChange`, `SubgroupFunctor.mem_baseChange`). Pulling back along the identity of
  $\operatorname{Spec} K$, regarded as a $k$-morphism, returns the original point.
- `valuation_eq_one_of_pow_eq_one`: an element $x$ of a valued field with $x^n=1$, $n\neq0$, has
  valuation $1$, because the value group with zero is linearly ordered.
- `mem_inertiaFixedField_of_pow_eq_one_of_coprime`: an $r$-th root of unity $x$ in the separable
  closure of $F$, with $r>0$ prime to $p$, lies in `inertiaFixedField F`. The finite extension
  $F(x)/F$ is unramified (`primeToResidueTorsionUnramified`), so it lies in the inertia fixed
  field (`finiteUnramifiedMaximality`).
- `exists_torsion_torusPoint_of_mem_center`: let $H$ be connected reductive over $k$ with a
  split maximal torus $i\colon \mathbb G_m^I\to H$, and let $K/k$ be an infinite extension in which
  every $r$-th root of unity comes from $k$. Then a point $x$ in the abstract center of $H(K)$
  with $x^r=1$ is the image under $i$ of a $k$-point $t$ of the torus with $t^r=1$, after
  extension of scalars to $K$ (`GaloisPoint.extend` applied to `rationalCoeffEquiv`). By the first
  item $x$ lies in the scheme-theoretic center. The center is contained in the centralizer of the
  maximal torus, which is the torus itself (`maximalTorusCentralizer`), so $x = i(t_K)$ for a
  $K$-point $t_K$ of the torus. Since $i$ is a monomorphism, $t_K^r = 1$. The coordinates of $t_K$
  (`splitTorus.pointsEquiv`) are units of $K$ whose $r$-th powers are $1$, so they come from units
  $u_j$ of $k$ with $u_j^r=1$. The $k$-point $t$ with coordinates $u_j$ satisfies $t^r=1$, and its
  pullback to $\operatorname{Spec} K$ is $t_K$, by the naturality of the global-sections
  isomorphism of affine schemes (`Scheme.ΓSpecIso_inv_naturality`) and
  `splitTorus.pointsEquiv_naturality`.

## Proof of the theorem

The model satisfies the hypotheses of `IntegralModel.exists_splitIntegralPinning_baseChangeUnramified`
(its special fibre is connected reductive by `isConnectedReductive_special_of_isReductive`). This
gives a coordinate split torus $i$ of $G_{F^{\rm nr}}$ that is a maximal torus with $i$ a
monomorphism, and a split integral pinning $P$ for the valuation of $F^{\rm nr}$ whose subgroup
$P.K$ is the group of integral points of the base change of the model to
$\mathcal O_{F^{\rm nr}}$.

The point $z$ is transported to a point of $G_{F^{\rm nr}}(F^{\rm sep})$
(`coefficientBaseChangeEquiv`); it remains central and $r$-torsion. Every $r$-th root of unity in
$F^{\rm sep}$ lies in $F^{\rm nr}$ by `mem_inertiaFixedField_of_pow_eq_one_of_coprime`, and
$F^{\rm sep}$ is infinite, so `exists_torsion_torusPoint_of_mem_center` gives an $F^{\rm nr}$-point
$t$ of the split torus with $t^r=1$ whose image $g = i(t)$, extended to $F^{\rm sep}$, is the
transported $z$.

The point $g$ lies in $P.K$ by the axiom `torus_mem_K` of the pinning: every root value of $t$ is
an $r$-torsion unit, hence of valuation $1$ and of order $0$
(`IntegerValuation.orderUnits_eq_one_iff`), and every character value of $g$ is $r$-torsion, hence
of valuation $1$, so $g$ lies in `characterValuationKernel`. Hence $g$ is an integral point of the
model over $\mathcal O_{F^{\rm nr}}$. Its image under `unramifiedUnit` is $z$, by
`coefficientBaseChangeEquiv_extend` and `coefficientBaseChangeEquiv_rationalCoeffEquiv`, which
compare the coefficient changes $F^{\rm nr}\to F^{\rm sep}$ in the two orders.
