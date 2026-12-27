# Real torus complexes and restriction of a Weil cocycle

The joint term in Mœglin–Waldspurger I.2.3 uses a general two-term torus complex. To work with its real Weil side, `RealPhase.Arrow` takes a homomorphism $p:N\to M$ of groups with involution. For character lattices the geometric differential is restriction from complex points on $M$ to those on $N$. On the dual side the differential is `dualMap p` and regularity requires continuity on evaluation at each integral form. There is no injectivity hypothesis on $p$.

Write $(c,d)$ for a dual cycle. Complex units act trivially, so the restriction $c_0$ of $c$ to $\mathbb C^\times$ is a homomorphism invariant under coboundaries. By the differential equation $c_0$ takes values in the kernel of `dualMap p`. In particular `contract_restriction` proves $E(c_0,a\circ p)=1$ for any point $a$ on $M$ when both lattices are finite free.

The cocycle identity at $(j,j)$ and the differential equation at $j$ give
$$c(j)(q)c(j)(q\circ\tau_N)=c_0(-1)(q),\qquad c(j)(k\circ p)=d(k)^{-1}d(k\circ\tau_M)$$
for integral forms $q$ on $N$ and $k$ on $M$. These generalize the identities of `KWeilDual` by retaining the restriction to complex units.
