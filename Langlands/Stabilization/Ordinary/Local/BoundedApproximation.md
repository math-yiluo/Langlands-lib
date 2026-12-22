# Weak approximation with boundedness away from split places

For a number field $K$, a finite set $S$ of finite places, and any set $U$ of finite places, `boundedDiagonal S U` is the image of
$$
\{a\in K^\times : a\in\mathcal O_v^\times \text{ for every finite }v\notin S\cup U\}
$$
in the product of the multiplicative groups of all archimedean completions and the completions at $S$. Each integral unit condition is imposed on the corresponding component of the principal idèle. This is the boundedness condition for the multiplicative group, applied to both $a$ and $a^{-1}$.

`BoundedApproximationStatement` asserts two density results in this product topology.

1. Density holds whenever $U$ contains all but finitely many places whose absolute norm is prime. Here the degree is measured over $\mathbb Q$.
2. Let $K/E/F$ be a tower of number fields with $E/F$ Galois. Take finite sets $B$ of finite places of $E$ and $V$ of finite places of $F$. Density holds with $U$ consisting of the places over $w\notin B$ in $E$ such that $w|_F\notin V$ and $w|_F$ splits completely in $E$. The extension $K/E$ can be arbitrary. The set $S$ is independent of $V$ and $B$.

The second assertion follows from the first because a prime of absolute degree one in $K$ has relative residue degree one at every step down the tower. Away from ramification, a degree-one prime in the Galois step forces complete splitting. Finite exclusions below remove only finitely many places of $K$.

The motivation is Arthur, *A stable trace formula III. Proof of the main theorems*, §8, Lemma 8.2, pp. 126–127. After passage to a general linear group over $E$, the density needed on a maximal torus amounts to approximating in the multiplicative groups of the field factors of a finite étale $E$-algebra. For one such factor $K$, take $S$ above the prescribed finite places and allow unboundedness outside $S$ only over completely split places outside $V$. The first assertion gives a direct arithmetic route to this step. This module states the single-field result. It does not identify the torus with its field factors or treat the surrounding Levi subset.
