# Induced real K-space of a twisted Levi family

Fix a real K-Levi space $L$ in a twisted K-space $K$. Its support $\Pi'$ consists precisely of the indices admitting the prescribed parabolic class. The Levi group $M_i$ and action $\theta_i$ in the rational chart come from the specified Levi space at $i$.

For a choice $B$ of Levi covers, `KLeviSpace.InducedSpace` equips these components with a twisted frame. Its `toKSpace` has index type $\Pi'$, so the rational charts form the same disjoint union as `L.points`. Each group map and origin shift comes from a `Comparison` restricting a corrected ambient map on the parabolic pair. The projection of the simply connected frame cocycle is the descent cocycle of that comparison. For all triples the ambient corrections satisfy
$$
g_{ik}=g_{ij}\varphi_{ij}(g_{jk}).
$$
Here $\varphi$ denotes the ambient frame.

`KLeviAssemblyStatement` asserts existence, with no cover or comparison supplied. It also permits any family of Levi covers, supported base $b$ and lifted comparisons $C_i:i\to b$. One can arrange $g_{C_i}\varphi_{bi}(g_{ij})=g_{C_j}$.

For two such induced spaces on the same $L$, even with different covers, there is a unique family $m_{ij}\in M_i(\overline{\mathbb R})$ satisfying `InducedSpace.Change`. The ambient corrections differ by left multiplication by the included $m_{ij}$. The Levi group maps differ by conjugation by $m_{ij}$, the space maps by twisted conjugation, and the projected cocycles by its coboundary. The family satisfies $m_{ik}=m_{ij}e_{ij}(m_{jk})$ for the first Levi frame $e$. This comparison is on the Levi groups and spaces. It makes no assertion of uniqueness for lifts of cocycles before projection.

The existence assertion is Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.3.5 (1), pp. 64–65, with the K-space laws of I.1.11 (1)–(5), pp. 16–17. Coherence and independence express consequences of the relative construction and the self-normalizing property of the parabolic pair.
