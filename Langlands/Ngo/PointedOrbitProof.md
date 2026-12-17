# Frames and Weyl orbits of lifts over a separably closed point

`Langlands.Ngo.pointedOrbit` proves `PointedOrbitStatement` from the module
[`PointedMonodromy`](PointedMonodromy.md). The setting is a twisted toral
cover `A : ToralTwist f ρ a` over a scheme $S$ over a field $k$, with its
Weyl action `W : A.Weyl`. We are given a separably closed field $\Omega$, a
point $r:\operatorname{Spec}\Omega\to S$ and a point $c$ of the twisted
quotient over $r$ that lies in the regular open. Assume $k$ has good
characteristic for the base $b$. The theorem gives a frame of $\rho$ over $r$
and a lift of $c$ to the twisted Cartan. It also shows that in every frame
$s$ each lift $x$ of $c$ is carried to each lift $y$ by exactly one constant
Weyl label $w$, through $W$ acting by the section $w_s$. The frame comes from
the étale local triviality of $\rho$. The lift and the Weyl label come from the
split case `toralRegularPoints` (see
[`ToralRegularPointsProof`](ToralRegularPointsProof.md)), which is where good
characteristic is used.

## A frame over the point

`PointedOrbit.nonempty_frame` uses only that $\Omega$ is separably closed. The
torsor $\rho$ has sections on the members of an étale cover of $S$. Some
member $U_i\to S$ contains the image of the point of $\operatorname{Spec}\Omega$.
So the base change $U_i\times_S\operatorname{Spec}\Omega$ is a nonempty scheme
étale over $\operatorname{Spec}\Omega$. By
`Langlands.AlgebraicGeometry.AlgebraicSpace.GaloisChartPoint.exists_separable_point`
it has a point with values in a
finite separable extension $L/\Omega$. Since $\Omega$ is separably closed,
`IsSepClosed.lift` gives an $\Omega$-algebra map $L\to\Omega$. Composing gives
a section over $\operatorname{Spec}\Omega$, hence a map from $r$ to $U_i$
over $S$. Restricting a section of $\rho$ on $U_i$ along this map gives a
frame over $r$.

## Points of split spectra

Give $\Omega$ the $k$-algebra structure whose spectrum map is $r\circ f$. Let
$B$ be a $k$-algebra. `PointedOrbit.pointEquiv` identifies points over $r$ of
the base change along $f$ of $\operatorname{Spec}B$ with $k$-algebra maps
$B\to\Omega$. A point corresponds to the map whose spectrum is its first
projection to $\operatorname{Spec}B$; this uses `Spec.homEquivAlgHom`. Two
facts about this identification are used:

- `PointedOrbit.pointEquiv_comp`: composing with the base change of
  $\operatorname{Spec}g$, for a $k$-algebra map $g:C\to B$, corresponds to
  precomposing the algebra map with $g$;
- `PointedOrbit.pointEquiv_apply_ne_zero`: if the first projection maps
  $\operatorname{Spec}\Omega$ into the principal open of $d\in B$, then the
  algebra map does not send $d$ to $0$. Here one uses that the preimage of
  $D(d)$ under $\operatorname{Spec}\varphi$ is $D(\varphi(d))$, and that
  $D(0)$ is empty.

So points over $r$ of the split Cartan and of the split quotient are
$k$-algebra maps from `toralAlgebra k X` and from `toralInvariants k P`.
The cover `toralCover` is the spectrum of the inclusion of the invariants.
The spectrum of `toralTransport k P w⁻¹` is the scheme transport of a Weyl
element $w$ (`toralSpaceTransport_hom`). On algebra maps, the cover is
therefore restriction to the invariants, and the transport by $w$ is
precomposition with `toralAction k P w⁻¹`. This inverse is the convention
that a left action on functions gives a right action on points.

## Reduction to the split case in a frame

Fix a frame $s$ over $r$. The charts of `A.base` and `A.space` in the frame
$s$ are bijections onto the points of the twisted spaces. Write $c$ as the
chart of a split point $c_0$, and let $a$ be the corresponding algebra map.
By `ToralTwist.regular_chart`, the assumption that $c$ lands in the regular
open says that $c_0$ lands in the principal open of the root discriminant.
Hence $a$ does not vanish on the discriminant. By the chart equation
`cover_chart` for the cover and injectivity of the chart, the chart of a
split point $x_0$ is a lift of $c$ exactly when the algebra map of $x_0$
restricts to $a$ on the invariants.

Existence of a lift: apply `toralRegularPoints` to $a$ in any frame.
The resulting algebra map gives a split point whose chart lifts $c$.

Simple transitivity: let $x$ and $y$ be lifts of $c$, the charts of $x_0$ and
$y_0$ with algebra maps $\xi$ and $\eta$. By `action_chart`, the action of
$w_s$ on $x$ is the chart of the transport of $x_0$ by $w$. By injectivity of
the chart, it equals $y$ exactly when $\xi\circ w^{-1}=\eta$, writing
$\xi\circ v$ for precomposition with `toralAction k P v`. By
`toralRegularPoints` there is exactly one $v$ in the Weyl group with
$\xi\circ v=\eta$. Thus $w=v^{-1}$ is the unique Weyl label carrying $x$ to
$y$.
