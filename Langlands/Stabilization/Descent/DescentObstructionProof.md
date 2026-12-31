# Finite index and the obstruction to a nonzero transfer sum

`descentObstruction` proves `DescentObstructionStatement` for the presented
classes $J$ (`DescentPresented.Classes M`) in a common torus chart. The two
fibres play different roles. The parameter fibre indexes the summands.
The rational fibre consists of global classes satisfying every prescribed
local condition. Its emptiness forces the sum to vanish.

## From the three tests to a finite parameter fibre

Write $Q$ for `D.H0`, $H=q_1(Q_1)q_2(Q_2)q_3(Q_3)$ and
$\chi_z=\mathrm{dual}(z)$ for the character of $Q$ attached to a parameter
$z$. Here $H$ is the subgroup called $Q_0$ in VII.6.6. Put
$Z_v=\operatorname{im}\phi_v$ for $v\notin V$. The homogeneous subgroup is

$$
P_0=\{z\mid p_1(z)=1,\ p_2(z)=1,\ r_v(z)\in Z_v\text{ for all }v\notin V\}.
$$

The proof supplies `Pairings` to `Edges.Tests`. The first pairing detects
the identity in the fixed subgroup. The second tests the central class
on single-place elements of the restricted product, where triviality gives
a local coboundary. The third identifies each inertia condition with
triviality on the corresponding single coordinate of $Q_3$. The first
conclusion of `Edges.Tests` combines these tests into
$z\in P_0\iff H\subseteq\ker\chi_z$.

`Bounds` supplies open local levels, the inclusion for the whole integral
product away from $V$, detection of openness by the restricted product map
and compact representatives modulo $H$. Applying `DescentAnnihilatorStatement`
gives openness and finite index. With the first annihilator identity and
the given duality isomorphism, it also gives

$$
\operatorname{Nat.card}(P_0)=[Q:H],\qquad
q\in H\iff \forall z\in P_0,\ \chi_z(q)=1.
$$

The index is nonzero, so `Nat.finite_of_card_ne_zero` gives finiteness of
$P_0$. For the parameter fibre, replace the two identities in the definition
of $P_0$ by the prescribed values $s,a$. If this fibre is inhabited, fix a
point $y$. For any point $x$ the two prescribed values cancel in
$x/y$, and $r_v(x)/r_v(y)\in Z_v$ by subgroup closure. Thus $x\mapsto x/y$
embeds the fibre into $P_0$. `finite_parameter_fibre` handles the empty
case separately. The injection $p$ with the given image induces an
equivalence from $J$ onto the fibre, so $J$ is finite as well.

## Transfer and rational realization

For any finite enumeration of $J$, put $\Delta=\sum_{j\in J}\delta_j$.
With the equivalence above, the reverse annihilator test, the root
calculation and the pairwise comparisons, `DescentRatioStatement` gives

$$
\Delta\ne 0\iff J\ne\varnothing\ \text{and}\ q\in H.
$$

Indeed, starting at $j$, translation by $z\in P_0$ multiplies $\delta_j$
by $\chi_z(q)^{-1}$ as on p. 862. The character sum vanishes for a
nontrivial character and equals $|P_0|$ for the trivial character.
The constants are units.

Suppose $\Delta\ne 0$. Nonemptiness of $J$ now gives access to `Recovery`,
including a good representative of $q$, transport and lifts for the second
and third images, and `DescentEmpty.FirstImage` for good representatives in
the first image. Apply `DescentEmptyStatement` with its seven component
premises, the same maps and the same parameter equivalence. Its character
on $P_0$ takes $z$ to $\chi_z(q)$, hence is trivial because $q\in H$.
Its realization implication gives a single global class in every
`target i`. If `DescentEmpty.fibre target` is empty, this contradicts
nonvanishing and proves $\Delta=0$.

The relative complex has trivial left term. In the first-image argument
on pp. 864–866, `WeylData.Laws` imposes the relative cocycle condition
on the lift in the independent centralizer torus before pushforward to
the ambient torus. The pushforward may have a kernel. The arithmetic
pairings, comparison data and geometric realization inputs remain
hypotheses. Identifying the presented datum classes with all the triples
in $J(H)$ is a separate geometric question.

The source is C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, VII.6.5–6, pp. 844–849, and VII.6.9,
pp. 857–868, especially the proposition on p. 857 and (7)–(8) on
pp. 862–864 (`moeglin-waldspurger-2016-twisted-stabilization-2`,
SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
