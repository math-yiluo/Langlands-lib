# Descent from complementary product tests

`PureDescentStatement` derives `FibreComparison.Descends` for the proper
terms of a packet comparison. It specializes `FibreDescent.Descent` by a
density argument. The application concerns the two expansions that enter
`LocalPacket.LiftedAt` in the discrete classifications of Arthur, *The
Endoscopic Classification of Representations*, Theorem 1.5.2, pp. 45–46,
and Mok, *Endoscopic Classification of Representations of Quasi-Split
Unitary Groups*, Theorem 2.5.2, pp. 34–35.

Fix component forms $X$, a distinguished finite place and its splitting of
symmetric tests. On the complementary space choose a topology and a family
$a_j$ whose complex linear span is dense. Require continuity of all
complementary operator and endoscopic factors. For a linear form $A$ on
symmetric tests and two factors $l,b$, `PureDescent.Product` requires
$$
 A(f\otimes a_j)=l(f)b(a_j)
$$
for every distinguished local test $f$ and every $j$, and continuity of
$g\mapsto A(f\otimes g)$ for each such $f$.

* `PureDescent.Operator` requires at most one regular element in the Weyl
  fibre of each component. If there is one, its term must be given by a
  linear form satisfying `Product` with the two operator factors.
* For every component $x$ with elliptic representatives,
  `PureDescent.Endoscopic` retains the based torus, conjugacy, invariance,
  translation and common Levi transfer of `FibreDescent.Endoscopic`.
  `Product` is imposed at the translated based element alone, with the
  endoscopic factors at $s_\psi x$.

Given the finite place product theorem, the regular and elliptic terms on
the entire symmetric space then descend separately to the operator and
shifted endoscopic component forms. The conclusion does not equate those
two forms. No existence of the topology, density, transfer data or local
identities is asserted.
