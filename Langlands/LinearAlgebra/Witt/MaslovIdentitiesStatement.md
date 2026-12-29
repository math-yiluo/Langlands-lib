# Alternation, normalization and the four-term identity

`Langlands.Witt.MaslovIdentities` states the transposition in Proposition A.2.5(1) and parts (3–4) of Fintzen–Kaletha, arXiv:2611.31396v1, Appendix A.2, p. 76. The ambient space is finite dimensional over a field of characteristic different from two. The pairing is alternating and nondegenerate. Every subspace named in the identities is Lagrangian, with arbitrary intersections allowed.

For the cyclic class $\tau$ of Definition A.2.2, the transposition law is $\tau(L,N,M)=-\tau(L,M,N)$. This expresses the sign as the additive inverse in `QW`. Together with `maslov_cyclic` this transposition generates the permutation law. Isometry invariance in part (2) is the symplectic automorphism case of `maslov_map`.

The second conjunct asserts that $\tau(L,M,N)=0$ if any two arguments agree. It is stated explicitly because the sign law alone would give only $2\tau=0$ in this case. The last conjunct is the homogeneous cocycle identity
\[
\tau(M,N,P)-\tau(L,N,P)+\tau(L,M,P)-\tau(L,M,N)=0.
\]
The module specifies these three assertions without proving them.
