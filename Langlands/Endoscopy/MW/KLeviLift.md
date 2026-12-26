# Simply connected lifts of comparisons of real Levi spaces

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.3.5, p. 64, the proof of (1) uses the surjectivity of (2). The two groups in (2) have distinct roles. For a `LeviCover` $B$, the target group $M_{sc}$ is `B.pre`, the inverse image of $M$ in $G_{SC}$. The source $M_{SC}$ is its derived subgroup `B.sc`, a simply connected cover of the derived group of $M$.

`KLeviLiftStatement` first states surjectivity on first Galois cohomology in terms of locally constant cocycles. A cocycle $c$ in $M_{sc}$ can be changed to $y c_\sigma\sigma(y)^{-1}$ for some $y$ in $M_{sc}$ so that the result comes from a cocycle in $M_{SC}$.

The second part applies this to components $i,j$ in the support of a real K-Levi space. A `LiftedComparison` includes a matching correction $x$ in $G_{i,SC}$ and a cocycle $v$ in $M_{i,SC}$ satisfying
$$
v_\sigma = x u_{ij,\sigma}\sigma(x)^{-1}
$$
after inclusion in $G_{i,SC}$. The projected cocycle governs descent of both the restricted group isomorphism and the twisted space map, and its class in $H^1(\mathbb R,M_i)$ is fixed by the twist. Such comparisons exist for every choice of cover. Any prescribed comparison with descent differs from a lifted one by a single Levi point acting on both maps and the projected cocycle as in `Comparison.Change`. Exhaustion of the fixed projected classes is a separate assertion.
