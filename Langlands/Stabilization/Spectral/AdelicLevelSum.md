# Sums of semi-finite representations locally finite in the level

`AdelicLevelSumStatement` is an auxiliary result for Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, volume II, X.5.8–X.5.9,
pp. 1216–1218. In the sum over endoscopic data only those unramified
outside the displayed set can contribute. The lemma expresses this
restriction as a hypothesis on constituents and keeps the weights arbitrary.

Use a common normalized family $S$ of irreducibles with lower bound `ram`.
`S.atRam r` uses the same representations and characters with the larger
lower bound $\mathrm{ram}\cup r$. For each index $j$, assume $a_j$ is
semi-finite with the additional places $r_j$. At each admissible $V$ the
indices with $r_j\subseteq V$ form the given finite set $E(V)$. Require
that a nonzero coefficient of $a_j$ at a constituent unramified outside
$V$ forces $r_j\subseteq V$. Also require a common real size bound across
all $j$ at each fixed choice of infinite types.

Then each summand is semi-finite with the original lower bound and so is
`weightedFamily`, whose coefficient at $i$ is $\sum_j z_j a_j(i)$. Each
projection at $(\nu,c^V)$ is the finite weighted sum of the projections
for $j\in E(V)$. On tests with units outside $V$, indices outside $E(V)$
have zero trace and the same finite sum formula holds for each infinitesimal
trace and the whole trace. The statement allows an infinite index set and
does not assert a uniform real bound from individual semi-finiteness alone.
