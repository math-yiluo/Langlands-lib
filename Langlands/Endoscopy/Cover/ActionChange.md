# Finite labels under a change of torus action

`ActionChangeStatement` gives a formula on representatives for the product
label of Kaletha, *Covers of reductive groups and functoriality*,
arXiv:2209.14357v2, §3.2, p. 52. It is derived by requiring the same
corrected central factor in the common torus on the two sides of (3.2.1).
The correction convention is (2.6.2), p. 33.

Write $Y$ for the common cocharacter lattice, with locally constant
ambient action $\rho$ and subgroup action $\rho'$. Let $f:N\to Y$ and
$g:M\to Y$ intertwine the corresponding actions on the simply connected
lattices with these actions on $Y$. The statement works for abelian
groups. Assume that $f$ is injective, that $g(M)\subseteq f(N)$, and
that the actions agree modulo $f(N)$. These are the lattice conditions
motivated by inclusion of coroot lattices and a relative Weyl action.
Write $j$ and $D_\sigma$ for the unique linear maps into $N$ with
$$
fj=g,\qquad fD_\sigma=\rho'(\sigma)-\rho(\sigma).
$$

There is a unique continuous homomorphism $R$ on the discrete groups of
pairs satisfying the transport and comparison properties below. Its
coordinates `TransportsPairs` on $p=(z,c)$ are
$$
 z'(\sigma,\delta)(y)=z(\sigma,\delta)(y)\,c(\delta)(D_{\sigma^{-1}} y),
 \qquad c'(\sigma)(m)=c(\sigma)(jm).
$$
If $c=1$ the ambient cocycle is unchanged. More generally, each normalized
locally constant lift $l$ of $c$ also lifts $c'$. The factor in the
first formula is the ratio of the two dual actions on $l(\delta)$,
so $z'(\partial_{\rho'}l)^{-1}=z(\partial_{\rho}l)^{-1}$. This also
explains why the differential must use the new action after transport.

For $p^n=1$ and a relative pair $a^2=1$ on the subgroup side, $aR(p)$
is killed by $m=\operatorname{lcm}(n,2)$. Its evaluation character into
$\mu_m$ equals the product of the character of $a$ and the pullback of
the character of $p$ along the Pontryagin dual of $R$, compared in
$\mathbb C^\times$. This power identity holds also for $n=0$, with
positive degrees used for finite covers. For lifts $x$ of the second
coordinate of $a$ and $l$ as above, $xl$ lifts the product's second
coordinate and its corrected factor is exactly the product in (3.2.1).
No finite-order condition on the central factors is needed.

The statement concerns the full pairs and their duals. It does not assert
that $R$ passes to the quotient by adjoint coboundaries or that a choice
of representatives gives the same first coordinate on that quotient.
