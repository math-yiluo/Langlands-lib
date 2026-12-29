# Transporting a local change over a finite Galois quotient

This is the local construction for adelic detection. Write $\Gamma$ for
the global Galois group and $A,B$ for the two cochains of an adelic cocycle
at index $i$. `Detection.exists_factors` applies compactness and local
constancy to
\[
  (x,g,h)\longmapsto (x\cdot A(g,h),x\cdot B(g)).
\]
Intersecting the resulting open normal subgroup with the subgroup at $i$
gives an auxiliary quotient $Q$ at an index $j$. All three arguments now
factor through $Q$, and the kernel acts trivially on the resolution lattices.
The resolution itself stays at $i$.

Fix a place, write $d$ for its decomposition homomorphism, $a,b$ for
specializations of $A,B$ on global arguments, and $\phi:T\to U$ for the
isogeny of local points. Assume a continuous cochain $t$ and a point $u$
satisfy the local change equations
\[
 a(d\sigma,d\tau)t(\sigma\tau)=t(\sigma)\,\sigma t(\tau),\qquad
 b(d\sigma)\,\sigma u=\phi(t(\sigma))u.
\]

## Choosing a section

The local group acts on $Q$ by left multiplication via $d$. For
$z(\sigma,x)=t(\sigma)/a(d\sigma,x)$, the first equation and the cocycle
identity give
\[
 z(\sigma\tau,x)=z(\sigma,d\tau x)\,\sigma z(\tau,x).
\]
Thus $p\mapsto z(\sigma,x)\,\sigma p$ transports the fiber at $x$ to the
fiber at $d\sigma x$ compatibly with composition. Each stabilizer is the
open kernel of the map to $Q$. On it the character lattice of $T$ has trivial
action, so evaluating $z$ at a basis element gives an ordinary continuous
multiplicative one-cocycle. `kernel_fixed` applies Hilbert 90 for open
subgroups in each coordinate and assembles the inverse witnesses into a
fixed point. `LevelFirst.exists_orbit_section` propagates these points along
orbits. The resulting function $f$ factors through $Q$ and satisfies
$f(d\sigma x)=z(\sigma,x)\,\sigma f(x)$.

## The two change coordinates

`Detection.coordinates` sets
\[
 T_g(x)=a(x,g)f(xg)/f(x),\qquad U(x)=\phi(f(x))u/b(x).
\]
Both depend only on the indicated classes in $Q$. Substituting the transport
law into the first formula cancels $t(\sigma)$ by division. In the second,
the local equation for $b$ cancels $\phi(t(\sigma))$. The two cocycle
identities then give equivariance in $x$ under the local group. Writing
$P_x(p)$ for specialization of $x\cdot p$, direct cancellation also gives
\[
 P_x(A(g,h))T_{gh}(x)=T_g(x)T_h(xg),\qquad
 P_x(B(g))U(xg)=\phi(T_g(x))U(x).
\]
`Coordinates` records these identities, equivariance and factorization.
No integrality condition on the original local changes is needed here.
