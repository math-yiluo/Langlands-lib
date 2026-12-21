# The product of quotient test spaces

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.1.2, printed p. 469, pass from the space $P$ of compatible
families to $IP$ by replacing each compact test space with the corresponding
orbital quotient. `CutoffQuotientStatement` isolates the general topological
assertion behind this passage.

Take the real smooth manifolds $X,A$, smooth height $H:X\to A$, compact tests
$D(X),D(A)$ and almost compact tests $D_{ac}(X)$ of `CutoffExtension`.
Write $T_b f=(b\circ H)f$ and let $M_b$ denote this multiplier on $D(X)$.
Suppose $K\subset D(X)$ is a closed complex linear subspace preserved by
all $M_b$, so these operators descend to $\overline M_b$ on $Q=D(X)/K$.
Let $q:D(X)\to Q$ be the quotient map.

* `cutoffClasses` sends $f$ to $(q(T_b f))_{b\in D(A)}$.
* `almostCompactKernel` is its kernel
  $K_{ac}=\{f\mid \forall b\in D(A),\ T_bf\in K\}$.
* `quotientCutoffs` is the induced map $D_{ac}(X)/K_{ac}\to Q^{D(A)}$.

Both quotients have their quotient topologies, starting with the locally convex
chart topology of `testTopology` on compact tests and the cutoff topology of
`almostCompactTopology` on almost compact tests. The assertion is that $K_{ac}$
is closed and `quotientCutoffs` is a closed embedding with image
\[
 \{\varphi\in Q^{D(A)}\mid \forall b,c\in D(A),\quad
    \overline M_c\varphi_b=\overline M_b\varphi_c\}.
\]
The cutoff formula is scalar multiplication as on pp. 468–469 and has no Haar
measure factor. The generalization to $K$ uses the local action of the height
cutoffs. A test equal to one on any given compact set of heights permits
comparison of representatives there.

For MW's invariant quotient the intended $K$ is the common kernel of the
strongly regular orbital integrals on compact tests. Identifying the resulting
$K_{ac}$ with the kernel specified by MW requires the orbital cutoff identity
$I(\gamma,\omega,T_b f)=b(H(\gamma)) I(\gamma,\omega,f)$ and the existence of
cutoffs equal to one at each height. This statement concerns the quotient
construction alone and does not define or assume any orbital integral.
