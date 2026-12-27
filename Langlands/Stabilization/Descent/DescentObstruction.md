# The obstruction to a nonzero transfer sum

`DescentObstructionStatement` relates the two annihilator calculations of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.6.5–6, pp. 844–849, to the proposition of VII.6.9, pp. 857–868. It provides the empty rational fibre input of VII.7.2, p. 873, for the same presented datum classes as `DescentPresentedStatement`.

## The index

Let $J$ be the presented classes of the torus chart, $p$ their parameter injection, $P_0$ the homogeneous subgroup cut out by both maps and the inertia conditions, and $Q$ the degree-zero cohomology of the relative complex. Use the image description and character tests from `DescentCharacterFibreStatement`. Set

$$H=q_1(Q_1)q_2(Q_2)q_3(Q_3)\subset Q.$$

`Pairings` records local detection and the three compatibilities with a given isomorphism from the parameter group to the continuous complex character group of $Q$. `Bounds` requires the local subgroup containments of the openness calculation, a restricted product map detecting openness and compact representatives modulo $H$. In particular openness, finite index and the reverse annihilator property are conclusions of the named annihilator argument. `Criterion` asserts that $H$ is open of finite index, $P_0$ is finite of order $[Q:H]$, and $J$ is finite. The explicit finite enumeration for the subsequent sum can therefore be chosen.

## The two obstructions

For a relative class $q$ and local constants $\delta_j$ put $\Delta=\sum_{j\in J}\delta_j$. With the pairwise transfer comparisons of VII.6.9(1)–(6) and the recovery data below, the conclusion is

$$\Delta\ne 0\quad\Longleftrightarrow\quad J\ne\varnothing\ \text{and}\ q\in H.$$

Moreover a nonzero sum implies a global rational class meeting every local condition. An empty rational fibre thus gives $\Delta=0$.

When $J$ is inhabited, `Recovery` supplies a good local family representing $q$, the transport and lifting data for the second and third images, and the geometric inputs of `DescentEmpty.FirstImage` for good families in the first image. In particular the correction on pp. 864–866 uses the original relative cocycle of the centralizer torus. The recovery data use the same three maps and the same distinguished set of places as the duality argument. The relative complex has trivial left term.

This calculation uses `DescentAnnihilatorStatement`, `DescentEmptyStatement` and its seven named components. The pairings, local tests, representative bounds, transfer comparisons and geometric inputs remain hypotheses. The result concerns the datum component in the common chart. Identifying it with the full triples and constructing the arithmetic data for a given triplet are separate questions.
