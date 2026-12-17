# Restricting discrete weights to an ordinary label

The closed sum $F$ at label $a$ lies in the closed sum $D$ of all the summands by monotonicity. Each summand is invariant, so `topologicalClosure_sSup_invariant` and `starProjection_map_comm` show that the projection onto $F$ commutes with the action.

Write $M$ for this projection, $p$ for the projection with codomain $D$ and $i$ for the inclusion of $D$. Then $p T M i=(p T i)(p M i)$ since $i p$ fixes the range of $M$. The trace class claim follows from `isTraceClass_precomp` on $D$.

For $d(P)=a$ the projection fixes every vector of $P$. Hence the compression of $(r X) B M$ to $P$ is $r$ times that of $X B$, and `operatorTrace_smul_any` gives the identity for the weight. For $d(P)\ne a$ pairwise orthogonality puts the entire closed sum $F$ inside $P^\perp$. Thus the projection vanishes on $P$ and so does the compressed trace.
