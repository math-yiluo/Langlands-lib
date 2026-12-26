# Transport of a pole on the Levi orbit: the proof

`transportPole` proves [`TransportPoleStatement`](TransportPole.md). The
statement and its sources are described on that page: Arthur, *The local
behaviour of weighted orbital integrals*, §3, pp. 237–240, and
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5, pp. 194–195. This page describes the Lean proof.

Write $t=χ(b)-1$, $x$ for the Levi quotient variable, $n$ for the radical
variable and $n'$ for the radical coordinate after `N.D.change`. The pole
hypothesis [`RankOne.Pole`](FilteredPole.md) gives a polynomial $u$ with
$u(0)\ne0$ and a polynomial vector $P$ with `Order P k k`, that is, some
component of $P(0,\cdot)$ is a nonzero polynomial, and

$$
 P(t,Δ_t(y))=t^k\,u(t)\,f(y)\qquad\text{for all } t,y .
$$

`ParabolicMotion.WallCoordinates` gives the measure $η$, the coordinate
$z_x$ and the linear maps $τ_x$ with the properties listed on the
statement page.

## The transformed numerator

All of this part is algebra over a field $F$ and a finite index type $κ$.

- `linear_apply` expands a linear map of $F^κ$ on the standard basis:
  $(τv)_j=\sum_i v_i\,(τe_i)_j$, from `LinearMap.pi_apply_eq_sum_univ`.
- `transform τ P` is the polynomial vector with components
  $\sum_i C(C((τe_i)_j))\,P_i$, where the two constant embeddings go from
  $F$ to the polynomials in the coordinate and then to the polynomials in
  the parameter.
- `eval_transform`: evaluating `transform τ P` at a parameter $t$ and a
  coordinate $y$ gives $τ$ applied to the evaluation of $P$.
- `coeff_transform` and `leading_transform`: the same holds for each
  coefficient in $t$, so the leading vector `RankOne.leading` of the
  transformed numerator is $τ$ applied to the leading vector of $P$.
- `order_transform`: over an infinite field, `Order P k k` implies
  `Order (transform τ P) k k` for invertible $τ$. Some component
  $P_j(0,\cdot)$ is a nonzero polynomial, so `MvPolynomial.funext` gives a
  point $y_0$ at which it does not vanish. The vector
  $(P_i(0,y_0))_i$ is then nonzero, hence so is its image under the
  injective $τ$. By `coeff_transform` some component of the transformed
  coefficient at degree $0$ has a nonzero evaluation at $y_0$, so it is a
  nonzero polynomial.

A nontrivially normed field is infinite (`NontriviallyNormedField.infinite`),
so `order_transform` applies to every $τ_x$, for every $x$.

## Measurability

Here $F$ carries its Borel structure and has a second countable topology,
as in the statement.

- `measurable_apply`: if $x\mapsto τ_x v$ is measurable for each fixed
  $v$, and $w$ is measurable, then $x\mapsto τ_x(w(x))$ is measurable.
  Each component is the finite sum $\sum_i w(x)_i\,(τ_xe_i)_j$ of
  `linear_apply`.
- `continuous_eval₂`: at a fixed parameter $t$, the map
  $y\mapsto P_i(t,y)$ is continuous, since it is the finite sum
  $\sum_m (\operatorname{coeff}_m P_i)(y)\,t^m$ of polynomial functions.

## The main proof

`transportPole` takes the same order $k$ and the same exponent $s$, so
$d=ks$ is the given relation. In `RankOne.PolynomialRatio` it takes the
index type $κ$, the dimension $n$, the denominator exponent $k$, the
measure $η$, the coordinate $z$ and, at the Levi variable $x$, the
numerator `transform (τ x) P`.

Put $c_b=t^k\,u(t)$. Since $χ(b)\to1$, $t\to0$ and $u(t)\to u(0)\ne0$ by
continuity of polynomial evaluation. Eventually $χ(b)\ne1$ and
$u(t)\ne0$, so eventually $c_b\ne0$. For $p=(x,m)$ define

$$
 v_b(p)=c_b^{-1}\,τ_x\bigl(P(t,z_x(m))\bigr),\qquad
 g_b(p)=\bigl\|(χ(b)-χ(b)^{-1})^k\,v_b(p)\bigr\|^s ,
$$

with Lean's convention $0^{-1}=0$ for the inverse. The required
properties are checked as follows.

1. Each $g_b$ is measurable. The vector $(P_i(t,z_x(m)))_i$ is measurable
   in $p$ by `continuous_eval₂` and joint measurability of $z$; then
   `measurable_apply` applies, followed by scalar multiplication, the norm
   and the real power.
2. For almost every $x$, the coordinate $z_x$ is quasi-measure-preserving
   by hypothesis, and `order_transform` gives the order of the
   transformed numerator.
3. The leading event is measurable. By `leading_transform` the leading
   vector at $p$ is $τ_x$ applied to the vector of evaluations
   $(\operatorname{coeff}_0P_i)(z_x(m))$, which is measurable by
   `measurable_apply`. The event is the preimage of the complement of
   $\{0\}$.
4. For every $p$, with $u_b=u(t)$ and $c=u(0)$, eventually

   $$
   t^k\,u(t)\,v_b(p)_j=(τ_xP(t,z_x(m)))_j
   =(\texttt{transform}\ τ_x\ P)_j(t,z_x(m)),
   $$

   using $c_b\,c_b^{-1}=1$ and `eval_transform`; the norm identity for
   $g_b$ holds by definition.
5. The pullback identity. Eventually in $b$, almost everywhere for the
   parabolic product measure, the hypothesis gives
   $z_x(n')=Δ_t(z_x(n))$ and $h(n)=\|τ_xf(z_x(n))\|^s$. By the pole
   identity, $P(t,z_x(n'))=c_b\,f(z_x(n))$. Linearity of $τ_x$ and
   $c_b\ne0$ give $v_b(x,n')=τ_xf(z_x(n))$. Hence
   $$
   g_b(x,n')=\bigl(\|χ(b)-χ(b)^{-1}\|^k\bigr)^s\,\|τ_xf(z_x(n))\|^s
   =\|χ(b)-χ(b)^{-1}\|^d\,h(n),
   $$
   by `norm_smul`, `Real.mul_rpow`, and `Real.rpow_mul` with
   `Real.rpow_natCast` and $d=ks$.

Only the axioms `propext`, `Classical.choice` and `Quot.sound` are used.
