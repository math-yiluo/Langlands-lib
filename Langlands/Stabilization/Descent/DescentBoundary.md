# The local boundary for the image of the descent map

`Langlands.Stabilization.Descent.DescentBoundaryStatement` isolates the
calculation for $\operatorname{im}q_\infty\subseteq\ker q_0$ in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.7.7, pp. 888–890. It uses the maps of `DescentArrows`.

## Local formula

At one place `DescentSquare.Ambient` supplies the ambient groups
$G_{\rm SC},G$ on geometric points, the covering map $\pi$ and the torus
embeddings. In particular a lift of a torus element belongs to the
covering torus. The comparison of the covering tori for $G$ and $G_\sharp$
uses `sharp.b`. The group called `S` in `Ambient` is $G_{\rm SC}$,
which need not be commutative.

Write $x,i,k,y$ for $x_{{\rm sc},v}$, the image of $\bar i_{{\rm sc},v}$
in $G_{\rm SC}$, $k_{{\rm sc},v}$ and $y_{\rm sc}$. The data `Lifts`
include
$$
 z_v\pi(x)=\zeta\pi(i)b\pi(k),\qquad \theta(\zeta)=\zeta ,
$$
where $b$ commutes with $\pi(i)$ and $k\sigma(k)^{-1}$ is central.
The following table gives the other data. Its middle column is the
degree $-1$ cochain evaluated in $G_{\rm SC}$ via the indicated torus
maps. Its last column is the degree zero term in each complex.

| Cocycle | Middle cochain at $\sigma$ | Last term |
|---|---|---|
| `one` | $i\sigma(i)^{-1}$ | $1$ |
| `two` | $\sigma(x)x^{-1}y\sigma(y)^{-1}$ | $z/z_v$ |
| `three` | $k\sigma(k)^{-1}$ | $\mathrm{sharp}^0(b)$ |
| `base` | $y\sigma(y)^{-1}$ | $n(\mathrm{sharp}^0(z))$ |

Here $n\circ\mathrm{sharp}^0$ represents $1-\theta$. The order of the
two factors of `two` follows the central pair of VII.7.6. In the
calculation on p. 889 they commute since both lie in the covering torus.
The same commutation follows from the given middle cochains for `base`
and `two`.

Let `total` be the product after applying `q1`, `q2`, `q3` to the
first three cocycles. The local conclusion `Comparison` exhibits a
covering torus element $t$ representing $\tau=xk^{-1}i^{-1}$ and gives
$$
 \mathrm{total}/\mathrm{base}=\partial(1,\mathrm{sharp}_B(t)).
$$
In this formula $\mathrm{sharp}_B$ means the forward map
`sharp.b` in degree $-1$. The differential is `CoeffComplex.boundary`.
The statement also gives equality of the corresponding classes.

## Global implication

The second conclusion assumes a homomorphism `diag` from global
hypercohomology to the restricted product, and a reduction to $Q$ killing
its image. For each $u$, a triple representing $q_\infty(u)$ must have
component images obtained by reducing three adelic classes. At every
place these classes and the localization of a single global class must
have representatives as in the table (`Components`). If $q_0$ induces
the prescribed product map, the image of $q_\infty$ lies in its kernel.

These hypotheses leave the choice of the arithmetic lifts, their
integrality, transport between the two torus diagrams and the global
origin of `base` as inputs. The reverse inclusion is a separate argument.
