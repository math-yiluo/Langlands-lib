# Support of the second crossing

In the length-additive reduction of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, v3, §2.3, p. 41, a root crossed in the second step must start on the same side of the wall as at the intermediate parabolic. The following Lie algebra formulation is derived for comparing convergence inequalities after changing the split torus.

For cocharacters $\chi,\psi,\xi$ of an affine group scheme over a field, `RationalWeyl.CrossingSupport` means
$$
\operatorname{Lie}(U_\psi\cap U_{-\xi}) \subseteq \operatorname{Lie}(U_\chi).
$$
Here $U$ denotes the dynamic unipotent subgroup. This condition only controls crossings from positive to negative in the second step.

For a locally finite type group and a common presentation by cocharacters $s,t,e$ through a split torus, `crossingSupport_iff` identifies the inclusion with
$$
\langle\alpha,t\rangle>0,\quad \langle\alpha,e\rangle<0
\quad\Longrightarrow\quad \langle\alpha,s\rangle>0
$$
for every relative root. Intersecting the inclusion with a nonzero root space gives the implication. Conversely, decompose the positive weights for $t$ into those negative for $e$ and their complement. Independence of the weight spaces makes the sum over the complement disjoint from the negative region for $e$. The sign implication now gives the inclusion on every remaining nonzero summand.

`BlockPairings.crossingSupport` deduces the condition from the three block pairings and a `MaximalMove`. It applies the between property to the negative of the pairing data and uses the common zero set to obtain strict positivity.
