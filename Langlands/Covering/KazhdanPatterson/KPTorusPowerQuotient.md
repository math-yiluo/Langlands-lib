# The power map between torus quotients

`kpTorusPowerQuotient` proves `KPTorusPowerQuotientStatement`. Suppose $\pi:B\to T$ is a continuous open surjective homomorphism to an abelian topological group. Let $Z$ be normal in $B$ and contain the kernel. Let $W\le T$ satisfy $W^n\subseteq\pi(Z)$. There is a continuous homomorphism
$$
\varphi:T/W\longrightarrow B/Z,\qquad tW\longmapsto bZ\quad (\pi(b)=t^n).
$$
A class $bZ$ lies in its image exactly when $\pi(b)\in T^n\pi(Z)$. In particular the image has index $[T:T^n\pi(Z)]$, with the convention that infinite index is represented by zero.

## Derivation

This gives the group-theoretic step for comparing the power map on an ordinary torus with lifts modulo the covering center. Factor the quotient homomorphism $B\to B/Z$ through $\pi$ by the kernel assumption. The resulting surjection $j:T\to B/Z$ is continuous since $\pi$ is a quotient map. Its kernel is $\pi(Z)$. Thus $t\mapsto j(t^n)$ factors continuously through $T/W$. Its range is $j(T^n)$, whose preimage under $j$ is $T^n\pi(Z)$ by `Subgroup.comap_map_eq`. Pulling back along the surjective $j$ preserves the index by `Subgroup.index_comap_of_surjective`.
