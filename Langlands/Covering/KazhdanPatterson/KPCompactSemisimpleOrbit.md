# Semisimple units in the closure of conjugates of a compact matrix set

Let $S$ be a compact set of $r$ by $r$ matrices over a characteristic-zero nonarchimedean local field $F$, with $r>0$. Suppose $b$ is invertible, left multiplication by $b$ is semisimple on the matrix algebra, and $b$ lies in the closure of the conjugates of $S$.

`kpCompactSemisimpleOrbit` proves `KPCompactSemisimpleOrbitStatement`. There is a single $a\in S$ such that $b$ belongs to the closure of the conjugacy orbit of $a$.

This internal reduction allows arguments on individual orbit closures to be used for compact families. The map to the sequence of characteristic polynomial coefficients is continuous and conjugation invariant. Its image on $S$ is compact and closed, so we can choose $a\in S$ with the same characteristic polynomial as $b$. By `kpSemisimpleInClosure` some $t$ in the orbit closure of $a$ is semisimple for left multiplication. The same coefficient argument applied to the singleton shows that $t$ has the characteristic polynomial of $b$, hence is invertible.

`kpSemisimpleToLin` transfers semisimplicity from left multiplication to the defining representation using the squarefree minimal polynomial and faithfulness of left multiplication. Now `BaseChange.semisimpleMatrix_conj_of_charpoly_eq` gives a conjugacy from $t$ to $b$. The orbit closure of $a$ is invariant under this conjugacy.
