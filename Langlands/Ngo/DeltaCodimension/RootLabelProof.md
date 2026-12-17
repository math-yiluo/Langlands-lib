# Root labels from twisted Cartan series

`Langlands.Ngo.DeltaCodimension.rootLabel` proves
[`RootLabelStatement`](CameralLabel.md). Fix a Weyl element $w$ and put
$N=|W|$, $\ell=\operatorname{ord}(w)$. By `weylOrderUnit`, $N$ is
invertible in the ground field $k$. Since $\ell\mid N$, the same holds
for $\ell$. The power $\zeta=\xi^{N/\ell}$ has order $\ell$, and
[`Local.ActsBy.of_dvd`](../Local/CameralArcProof.md) restricts the action
of the given inertia element $\sigma$ to this rotation at level $\ell$.
Thus [`kummerSeries`](KummerSeriesProof.md) gives an embedding $E$ of
$k[[u]]$ into the geometric generic field with $u^\ell=t$.

## Comparing orders

For a series $y$ of toral Lie algebra elements, write $p(y)$ for
`toralArc y p`. By `coeff_character`, the coefficient of $u^j$ in the
linear function associated to a character $z$ is $y_j(1\otimes z)$.
In particular it is `rootForm k P i (y j)` for $z=\alpha_i$.
The order comparison of $E$ and `PowerSeries.order_eq_nat` therefore
identify `HasScaledOrder` of $E(\alpha_i(y))$ with vanishing below degree
$m_i$ and nonvanishing at degree $m_i$. This equivalence is `root_order_iff`.

For any cameral lift $x$ with these scaled orders, every $x(\alpha_i)$
is nonzero. Their product is the image of the discriminant of the base
arc, so the latter is nonzero too. This argument in `regular_of_root_orders`
also applies to the empty root system, whose product is one.

## From the stratum to a lift

Choose a twisted series $y$ witnessing membership in the
[quotient stratum](RootStratum.md) and set $x(p)=E(p(y))$. The identity
for invariants defining the stratum and the base expansion formula for
$E$ make $x$ a cameral lift. The coefficient tests give its scaled orders
and hence generic regularity. Now `Local.cameralMonodromyOfRegularArc`
supplies the free orbit condition at $x$.

To determine the monodromy, `rotate_toralArc` compares $\sigma\circ x$
with $x\circ\operatorname{toralAction}(w)$. Both are $k$-algebra maps,
so `toralAlgHom_ext` reduces equality to characters. At degree $j$ the
twisted condition says $\zeta^j w y_j=y_j$. Evaluating at $1\otimes wz$
and using the contragredient action gives
$$
\zeta^j y_j(1\otimes z)=y_j(1\otimes wz).
$$
The left side is precisely the rotated coefficient by `KummerSeries.rotate`.
This proves the orbit equation for $w$, whose uniqueness gives $\pi_x(\sigma)=w$.

## From a label to the stratum

Given a lift with the specified label, generic regularity follows from
the same product calculation. Substitute $\pi_x(\sigma)$ for $w$ and
apply [`cameralSeries`](CameralSeriesProof.md) with the chosen $E$. It gives a twisted
series $y$ with $x(p)=E(p(y))$ for every toral function $p$. Applying
`root_order_iff` to the scaled orders recovers the precise coefficient tests for
the prescribed $m$. For an invariant $p$, the lift equation identifies
$E(p(y))$ with the image under $E$ of the expanded base value. Injectivity
of $E$ gives the equality of series required in `rootStratum`.
