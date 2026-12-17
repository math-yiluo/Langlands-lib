# Refinement of Lie orbits under the simply connected cover

`Langlands.Endoscopy.Weighted.SimplyConnectedOrbitsStatement` gives the
orbit argument used to pass from (5) to (6) in Waldspurger,
*À propos du lemme fondamental pondéré tordu*
(`waldspurger-2009-twisted-weighted-fl`), §5.4 p. 154. It uses the
representatives of §4.4 p. 144.

Let $\pi:S\to R$ be a group homomorphism. Let $R$ act on $V$ and $W$
and let $\mathrm{pr}:V\to W$ be equivariant. Suppose $C\subseteq V$ is
$R$-invariant and $\mathrm{pr}$ is injective on $C$. A family $X:I\to V$
satisfies `LieOrbitRepresentatives R C X` when its points belong to $C$,
their $R$-orbits cover $C$, and two indices giving points in the same
orbit coincide. The empty family is allowed for $C=\varnothing$.

For each $x\in V$, `SCOrbitIndex π x` is the quotient of $R x$ by
the action of $\pi(S)$. For $c$ in this quotient, choose a point in
the corresponding orbit and a $g\in R$ carrying $x$ to that point.
`scOrbitTransporter π x c` is $a_c=g^{-1}$. The statement asserts
that, given the representatives $X$, the family `scOrbitPoint π pr X`

$$
  (i,c)\longmapsto a_c^{-1}\cdot\mathrm{pr}(X_i),
  \qquad i\in I,\qquad c\in\pi(S)\backslash R X_i
$$

represents the $\pi(S)$-orbits in $\mathrm{pr}(C)$ exactly once.
For each fixed $i$, the map $c\mapsto a_c$ is injective, so its image
can serve as $A_{X_i}$. The statement also gives finiteness of the
pair index if $I$ is finite and there is a subgroup $Z\le R$ acting
trivially on $V$ for which $\langle\pi(S),Z\rangle$ has finite index
in $R$. Indeed, adjoining $Z$ leaves the orbits unchanged.

In the intended application $R$ and $S$ denote the rational points of
the Levi and its inverse image in the simply connected cover. The
actions are adjoint actions. Projection to the simply connected Lie
summand is injective on a class with fixed central component. The image
of the connected centre of the ambient group is the intended source
of $Z$. Identifying the projected class with the one matching $\bar Y$
and verifying the finiteness hypotheses for these groups require
separate arguments. The displayed points use $a^{-1}X_{\rm SC}a$ as
in the integral in (5). The prose following (5) reverses this
conjugation. The same $a$ must be retained when using a weight
$\omega(a)$.
