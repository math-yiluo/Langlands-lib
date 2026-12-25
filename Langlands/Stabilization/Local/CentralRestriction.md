# Centrality modulo the connected fixed torus

`MatrixParameter.central_representative` proves the group-theoretic
step in the assertion of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, X.7.5, p. 1235, that the
restriction $\chi_{\delta''}$ of the cocycle to $W_E$ takes values in
$\widehat U=Z(\widehat M)\widehat T^{\widehat\theta,0}/\widehat
T^{\widehat\theta,0}$ (`DualTwist.U`). For a pinned twist
$\widehat\theta$ of finite order and $t\in\widehat T$ with
$t/\widehat\theta(t)\in Z(\widehat M)$, the theorem states that the
image of $t$ in $\widehat T/\widehat T^{\widehat\theta,0}$ lies in
$\widehat U$: modulo the **connected** fixed torus, $t$ is congruent to
a central element.

Let $m>0$ be a period of the pinned twist. Put $K=\widehat T^{\widehat
\theta}$, $K^0=\widehat T^{\widehat\theta,0}$ and $n=|K/K^0|$, using the finite image of $K$ in the first
quotient proved in `DualTwist.finite_image`. For each complex unit
choose an $mn$-th root, with a single choice for equal inputs. On each
simple coroot prescribe the chosen root of the value of $t$ there.
The simple coroot basis gives a character of the coroot lattice,
and `Topology.exists_complex_character_extension` extends it to a
character $y$ of the entire cocharacter lattice.

The original values of $t$ agree on every cycle of simple coroots
because $t/\widehat\theta(t)$ is central. Their chosen roots therefore
also agree on each cycle. The product

$$
 s=\prod_{j=0}^{m-1}\widehat\theta^j(y)
$$

is fixed by shifting the factors through one period. Its $n$-th power
lies in $K^0$ and agrees with $t$ on every simple coroot. As these
generate the coroot lattice, $t/s^n$ is central and has the same image
as $t$ in $\widehat T/K^0$.
