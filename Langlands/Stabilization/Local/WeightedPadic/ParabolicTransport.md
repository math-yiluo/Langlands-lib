# Comparing standard operators across a single wall

`AdjacentTransportStatement` isolates the composition and equivariance
properties of standard operators used in `ChangeParabolicStatement`.
`ChangeParabolicReductionStatement` asserts that they suffice, together
with `BlockRegularityStatement` and `CentralVanishingStatement`. Both
are internal statements. The comparison is motivated by the formula
for the chamber operator in Waldspurger, *La formule des traces locale
tordue*, arXiv:1205.1100v2, §2.7, p. 39.

## Two ratios

Fix two rational chamber systems with the same indexed parabolics and
linear height realization. Assume a full lattice and an admissible
ambient character. The old base $P$ and the new base $P'$ are adjacent
along $v$, the restriction of a root $\alpha$ positive in $P$. Work with
blocks of the same open level for a fixed tempered inducing datum.
Suppress the common imaginary parameter $s$. For each chamber $Q$ put
\[
 F_Q(\ell)=J_{Q|P}(0)^{-1}J_{Q|P}(\ell),\qquad
 V_Q(\ell)=D_Q(0)D_Q(\ell)^{-1},\qquad
 D_Q=J_{P|Q}J_{Q|P}.
\]
The argument of each operator denotes displacement from $s$.
The first two expressions are `forwardRatio` and `muRatio`. Primes
indicate the second block with base $P'$.

`WallTransport` asks for maps $A_\ell$ between the blocks, continuous
at zero with $A_0$ invertible, and a function $U$ of one real variable
with $U(0)=1$, differentiable at zero. With $t=\ell(v)$ it requires
the following identities for all sufficiently small $\ell$.

| Sign | Forward identity | Product identity |
|---|---|---|
| $\alpha\in Q$ | $F'_Q(\ell)A_\ell=A_0 F_Q(\ell)U(t)$ | $V'_Q(\ell)A_0 U(t)=A_0 V_Q(\ell)$ |
| $\alpha\notin Q$ | $F'_Q(\ell)A_\ell=A_0 F_Q(\ell)$ | $V'_Q(\ell)A_0=A_0 V_Q(\ell)U(t)$ |

Also $U(t/2)$ commutes with $F_Q(\ell)$ and $U(t)$. The intended $A$
is the standard operator from $P$ to $P'$. With $B$ the reverse
operator, the intended $U(t)$ is $(B_0 A_0)^{-1} B_\ell A_\ell$ in
the old block. For $\alpha\notin Q$ one factors the path from $P$ to
$Q$ through $P'$. For $\alpha\in Q$ one factors the path from $P'$ to
$Q$ through $P$. Taking ratios removes constant measure factors. The
identities incorporate naturality of the return product and its
dependence on one wall coordinate. They are stated for operators,
allowing a reducible inducing representation.

For each pair of blocks and realizations, `AdjacentTransportStatement`
requires these conditions on a dense subset of the two regular sets
(dense in the whole imaginary torus). At each such point $A_0$ must
also intertwine the compressed integrated twisted actions for every
test whose two actions factor through the given block inclusions.

## Why these identities enter the reduction

Write $M_Q(\ell)=V_Q(\ell/2)F_Q(\ell)$. The identities give
$M'_Q(\ell) A_\ell U(t/2)$ equal to $A_0 M_Q(\ell)$ times $U(t)$ on
the positive side and $U(t/2)^2$ on the negative side. Their difference
in right factors has zero derivative at zero. Multiplying the positive
part of $M$ by $t$ gives a smooth chamber family, since $t$ vanishes on
the wall where the sign changes. Its weighted sum has a finite limit,
so the difference in factors contributes zero. This explains the half
shift in the reduction. The operator identities themselves concern the
individual standard fractions before summing and taking the limit.
