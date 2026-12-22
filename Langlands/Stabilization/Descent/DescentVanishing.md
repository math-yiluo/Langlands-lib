# Two character sums in global descent

`Langlands.Stabilization.Descent.DescentVanishingStatement` is the character
argument for Proposition VII.7.1 of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, p. 872. The calculation is at one auxiliary
set $V'$ satisfying the required generation and transfer conditions. The
hypotheses describe the case where there are rational representatives. The
empty sum case needs no character argument.

## The local average

`descentAverage a` is the expression of VII.7.1(3) in a complex module $E$.
It sums over $d\in D=\dot D_F[d_V]$ the normalized sum over a finite group
$U_d$. We index by the quotient on p. 872, with a choice of representatives,
so that the group law need not be multiplication of the representatives.
The vector $a(d,u)$ incorporates the weight $\omega(uh[d])$ multiplying
$\bar f[d,u]$, and $z(d)$ is the term at the identity.

The first hypotheses express the inputs of VII.7.4 (pp. 876–878). In the
common adelic stabilizer `I` there are two characters `ω` and `ωH`.
Their ratio on the chosen lifts `s d` factors as a character $\sigma_d$ of
$U_d$, and $a(d,u)=\sigma_d(u)z(d)$. The two characters act identically on
$z(d)$ over the distinguished places (subgroup `V`). On `M` they agree as
characters. The generation assumption packages the argument on p. 878.
For each $d$, the lifts, `V` and the other subgroups on which agreement is
known generate `I`. The latter can be combined into `M`, including rational
points, the kernels of the local quotients and the relevant compact groups.

## The global average

The bijection $e:D\simeq A$ is the parametrization by the finite group $U$
of VII.7.3 and VII.7.5. Write $T=Q_\infty$. The image of `qInf` from $A$ to
$T$ is assumed to be the kernel of $q_0:T\to Q$ as in VII.7.7 (p. 888).
The map $q_0$ is assumed continuous and open. This is a sufficient topology
hypothesis for the continuity and extension step on p. 899. Openness of
the map is stronger than openness of its image alone.

On agreement of the two characters, the input from VII.7.8 (pp. 894–899)
is a continuous character $\eta$ on $T$ with restrictions $\omega_1$,
$\omega_2$, $1$ along the maps $i_j:Q_j\to T$, together with (5) on p. 896,

$$z(d)=\eta(q_\infty(e(d)))^{-1} z_0.$$

Here $z_0$ is the weighted term for the distinguished representative.
`dual` realizes every continuous complex character of $Q$ by an element of
$P$. The last hypothesis is the direction of VII.6.4–6.6 used in VII.7.9.
If the character of a parameter has the three prescribed restrictions along
$q_0 i_j$, the parameter lies in the image of $p:J(H)\to P$.

The conclusion is that a nonzero double average forces equality of the two
characters, constancy of $z$ with value $z_0$ and a member of $J(H)$ with
those restrictions. In particular the average vanishes when $J(H)$ is empty.
The statement isolates this implication. It assumes the indicated geometric
identifications, equivariance, topology, exactness and duality, and does not
construct the transfers or establish the hypotheses for large $V'$.
