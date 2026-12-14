# Trace class from simultaneous fixed levels

For an isometric group action $\pi$ on a complex Hilbert space, a family of homomorphisms $j_p$ and a subspace $X$, `kpJointFixedSpace` consists of the vectors of $X$ fixed by every $\pi(j_p(g))$ with $g\in U_p$. This space is closed when $X$ is closed, by intersection of closed equalizers. In that case `kpJointFixedProjection` is its orthogonal projection $Q_U$.

Suppose $X$ is closed and invariant under the local actions, with orthogonal projection $P$. The action of each local element and its inverse preserve $X$, so adjointness gives commutation with $P$. If a bounded operator $B$ commutes with the local actions, then $PBP$ commutes with them too.

`kpFiniteTestProduct_fixed_traceClass` considers finitely many local groups with commuting images at distinct indices, under the topological and continuity hypotheses for `exists_kpFiniteTestProduct_level`. Assume $PBQ_U$ is trace class for every family of open subgroups. For a finite product $T$ of integrated Schwartz–Bruhat tests, choose a family $U$ fixing its range by that level lemma. Both $B$ and $P$ commute with $T$ by integration. Hence $TP=PT$ has range in $X$ and is fixed by $U$, giving $Q_U TP=TP$. Consequently
$$
T(PBP)=(PBQ_U)(TP).
$$
This is trace class by the ideal property and has range in $X$. The argument uses no invariance of $X$ under $B$.
