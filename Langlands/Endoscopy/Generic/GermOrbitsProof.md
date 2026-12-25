# Choosing the lower representatives

`Langlands.Endoscopy.Generic.germOrbits` proves `GermOrbitsStatement` at all
universe levels.

**Lower indices.** Let $L$ be the subtype of points $y \in N$ lying in no orbit
$G\cdot x_a$. The lower index type $K$ is the range of the orbit map
$L \to \operatorname{Set} Y$, $y \mapsto G\cdot y$. This range is contained in
the range of the orbit map on $N$, which is finite by hypothesis, so $K$ is
finite; this gives the `Fintype` field of the `CharacterGerm`. For each orbit
$j \in K$ choose a point $z_j \in L$ with $G\cdot z_j = j$. Thus $z_j \in N$
and $z_j$ lies in no orbit $G\cdot x_a$. The dimension hypothesis for points of
$N$ outside these orbits gives $\dim z_j < d$, which is the field `smaller`
with lower dimension $\dim z_j$.

**Distributions and coefficients.** The regular distribution at $a_0$ is the
given $R_0$. At every other index $a$, and at every lower index $j$, it is a
quotient orbital distribution chosen from the existence hypothesis on $N$,
applied to $x_a$ or $z_j$. Both coefficient arrays are set to zero. The
statement imposes no condition on them.

**Covering.** For the inclusion of $N$ in the union, a point $y \in N$ either
lies in some orbit $G\cdot x_a$ or belongs to $L$. In the second case its own
orbit is an index $j \in K$, and $G\cdot z_j = G\cdot y$ gives
$y \in G\cdot z_j$ by `MulAction.orbit_eq_iff`. The reverse inclusion holds
because $N$ is $G$-stable and contains every $x_a$ and every $z_j$.

**Disjointness and uniqueness.** If $x_a \in G\cdot z_j$, the two orbits are
equal, so $z_j \in G\cdot x_a$, contrary to $z_j \in L$. If
$z_j \in G\cdot z_k$, then $j = G\cdot z_j = G\cdot z_k = k$ as sets, so
$j = k$ as elements of the subtype $K$.

**Orbital and modulus conclusions.** The quotient orbital property at $x_{a_0}$
is the hypothesis on $R_0$. At the other indices and at every $z_j$ it is the
specification of the chosen distribution. The modulus conclusions are the
`OrbitModulus` hypothesis at points of $N$. For the regular family, the
assigned dimension $\dim x_a$ is rewritten to $d$.
