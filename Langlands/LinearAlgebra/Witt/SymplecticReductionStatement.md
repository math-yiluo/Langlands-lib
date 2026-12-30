# Symplectic reduction and the Maslov class

`Langlands.Witt.SymplecticReduction` states Lemma A.2.6 and Proposition A.2.7 of Fintzen–Kaletha, arXiv:2611.31396v1, Appendix A.2, p. 77. Let $(V,\eta)$ be a finite-dimensional symplectic space over a field of characteristic different from two. The definition `moveTo η U W` is the subspace $W^U=(W\cap U^\perp)+U$.

For isotropic $U$, taking the orthogonal complement commutes with $W\mapsto W^U$ for every subspace $W$. Write $A=U^\perp$ and $S$ for the inverse image of $U$ under the inclusion of $A$ into $V$, so $S$ represents $U$ inside $A$. The assertion supplies an alternating nondegenerate form on $A/S$ whose pullback is $\eta$ restricted to $A$. Surjectivity determines it uniquely. For a Lagrangian $L$, both $L^U$ in $V$ and its quotient image $R(L)$ in $A/S$ are Lagrangian.

The condition `T L M N` says that $L,M,N$ are Lagrangian and that
\[
U\subseteq(L\cap M)+(M\cap N)+(N\cap L).
\]
The first conjunct asserts isotropy of $U$ under this condition. Thus the quotient construction applies, and the final conjunct gives both equalities
\[
\tau_V(L,M,N)=\tau_V(L^U,M^U,N^U)=\tau_{A/S}(R(L),R(M),R(N)).
\]
The statement allows any subspace of the indicated sum, including zero. The module does not prove the assertions.
