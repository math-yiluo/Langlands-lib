# Levi coordinates for a regular toral parameter

`LeviCoordinates p D S` records the lattice identifications needed to
apply the toral quotient in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §1.1, to `Weighted.ToralOrbit`. Write $T$ for the torus of the
split pinning $p$. The integral equivalence $e:X_D\to X^*(T)$ uses the
whole lattice, including central directions. A bijection $j$ from the
roots of $p$ onto $S$ matches roots via $e$ and identifies coroot
functionals on **all** characters. These are hypotheses on the realization
of the Levi. No choice of Levi from an arbitrary subset $S$ is asserted.

The reflection formula gives $e s_{j(i)} e^{-1}=s_i$.
Mapping the generated subgroup therefore gives exactly the weight image
of the Levi Weyl group (`weyl_image`). For an additive Lie coordinate
$X:X_D\to K$, `coordinates` extends $X\circ e^{-1}$ to the symmetric
algebra of $K\otimes_{\mathbb Z}X^*(T)$. Ambient regularity gives a
nonzero value at every Levi root, hence a unit for the product of the
root differentials over $K$.

`orbit_iff` tests equality modulo `leviWeyl D S` by the existence of a
Weyl element $w$ of the actual Levi with
$y\circ w^*=x$, where $w^*$ sends the linear function for a character
to the linear function for its translate. Both directions follow by
checking these generators and using `weyl_image`. In particular the
restrictions of $x$ and $y$ to the toral invariant ring agree.

Finally, if $a'=v a$ on characters, `changePoint_twist` expresses the
change for $a'$ as the change for $a$ followed by the left action of $v$
on vectors, which precomposes with $v^{-1}$. For $v\in W_S$ the two
changes give equal orbits in the $S$-quotient (`toralOrbit_twist`). This
leaves the twist visible on a smaller quotient where $v$ need not belong
to the smaller Weyl subgroup.
