# Compact induction on the orbits of the evaluated support

`CuspidalInduction.DiscreteOrbitDecompositionStatement` states the following result. Let $G$ be a topological group acting on a topological space $X$ with open point stabilizers. Fix a smooth representation $\pi$ on $V$ over any field $k$. Suppose $P_x$ are equivariant idempotents on $V$ and $P_z P_y P_x=P_zP_x$ whenever $y\in [x,z]$. Here the segments are supplied sets, and `HasArcs` means that for $x\ne z$ the segment contains a continuously and injectively parametrized copy of the unit interval. Suppose $\Lambda=\{x\mid P_x\ne 0\}$ is discrete in its subspace topology. No continuity of the action on $X$, local finiteness, admissibility, generation or dimension bounds are required.

The family is separated, meaning in particular that $P_zP_x=0$ for distinct points. Write $W_x=\operatorname{im} P_x$ and $W=\sum_{x\in\Lambda}W_x$. The latter is the subrepresentation `generated`, since `SeparatedFamily.translate` carries each summand to another one. `ActiveOrbits` restricts the orbit relation to `Active` (the set $\Lambda$ as a type) and takes its quotient. `OrbitSection` chooses a point $x_i$ in each class $i$. `chosenSection` supplies such a section even for empty support.

`SeparatedFamily.Decomposes` specifies smooth actions and equivariant linear isomorphisms

$$
\bigoplus_{i\in G\backslash\Lambda}\mathrm{c\text{-}Ind}_{G_{x_i}}^G W_{x_i}
 \xrightarrow{A} \bigoplus_{x\in\Lambda} W_x \xrightarrow{B} W .
$$

`orbitAction` acts componentwise on the Library compact inductions. The point action transports the $x$-entry by $\pi(g)$ to $gx$. The map $B$ adds the inclusions and its inverse extracts $P_x w$. On each summand $BA$ is exactly `inducedInclusion`. For the left convention $f_i(g)=F_i(g^{-1})$ given by `LeftModel.invert`, the $gx_i$-entry of $AF$ is $\pi(g) f_i(g)$, and the left function for $A^{-1}a$ takes value $\pi(g^{-1})a_{gx_i}$ at $g$. The inverse maps land in algebraic direct sums, with compact support modulo each open stabilizer in the inducing functions. Any two choices $r,r'$ have the same point sum, so the change of representatives is $A_{r'}^{-1} A_r$. In particular if $x'_i=h x_i$ the new left function at $g$ is $\pi(h)f_i(gh)$.

`OrbitConsequences` gives $W=0$ for empty support. If $W$ is irreducible, the support is nonempty with just one orbit and each active fiber is irreducible under its full stabilizer. If the support has one orbit and $W=V$, the original inclusion map at any active point is bijective, even when $V$ is reducible.

## Origin

This is an internal generalization of [the internal sum](FiberSum.lean) (`SeparatedFamily.direct_sum`) and [reconstruction](Induction.lean) (`recover_value`, `inducedInclusion_bijective`). The unchanged [inclusion](Statement.lean) and [inversion comparison](LeftSum.lean) (`LeftModel.sum_invert`) fix the coset convention. The additional orbit sum comes from grouping the independent images by their orbit relation. The geometric condition uses [the arc definition](Discrete.lean) with subspace discreteness in place of its local finiteness test. This file defines the objects and the proposition.
