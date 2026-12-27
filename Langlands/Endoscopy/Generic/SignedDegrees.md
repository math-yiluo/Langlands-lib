# Power degrees and commutator rank for a signed shift

Let $E/F$ be a finite field extension in characteristic zero and let $\sigma$ be an $F$-automorphism with square one. The map $i$ identifies a finite dimensional $F$-space $T$ with all matrices of size $n+1$ skew for the signed adjoint attached to $\sigma$. Suppose $i(z)$ is the opposite unit shift.

`SignedDegreesStatement` gives separation by the restricted product trace and closure of the skew space under commutators. It also gives a single finite list of nonzero $u_j\in E$ and degrees $0\le k_j\le n$. Each $u_j i(y)^{k_j}$ is skew for every $y$. When $i(y)$ has nilpotence index $n+1$, these matrices are an $F$-basis of the skew matrices commuting with $i(y)$. The rank over $F$ of $w\mapsto [i(z),i(w)]$ is
$$
\sum_j 2k_j.
$$

This is an algebraic specialization of the dimension criterion `DegreeSumStatement` for the trace-power slices. The common basis comes from `SignedPowersStatement`. The trace pairing with the commutator at $z$ has the skew centralizer as its radical. Conjugation by the principal torus at two sends the shift to four times itself, preserves the trace pairing, and acts on the radical with exponents $2k_j$. No assertions on measures or coverage of a trace fiber are made here.
