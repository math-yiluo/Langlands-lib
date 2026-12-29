# Proof of the local descent criterion for Howe finiteness

Write \(v_L(x)\) for the vector of values on the test of \(x+L\). The quotient
by any open subgroup is discrete, so a compact set of centers gives only
finitely many cosets and hence finitely many value vectors. For \(M\subseteq L\)
compact open, choose a finite set of representatives \(R\) for \(L/M\). Splitting
the indicator of \(x+L\) gives \(v_L(x)=\sum_{t\in R}v_M(x+t)\).

Call a set \(C\) good at level \(L\) when a single finitely generated subspace
contains all \(v_L(x)\) with \(d_n x\in C\) for some \(n\). Goodness passes to
subsets and finite unions. By compactness, a compact set is good if each point
has a good neighborhood. For a compact set and any bounded range of scales
there is always a finite span bound by compactness of the inverse images.

Induct on \(r(z)\) to prove that every nonzero \(z\) has a good neighborhood at
each level \(L\). Choose \(M,U,K\) as in `CosetDescent`. The induction hypothesis
and compactness give goodness of \(K\) at level \(M\). Add to the resulting
subspace the finite span for \(U\) through the threshold for the recurrence.
Induction on the scale using the recurrence gives goodness of \(U\) at level
\(M\). Choose neighborhoods \(P\) of \(z\) and \(S\) of zero with \(P+S\subseteq U\).
For all large \(n\), the finitely many \(d_n t\) for \(t\in R\) lie in \(S\).
Thus if \(d_n x\in P\), the decomposition of \(v_L(x)\) takes place within the
bound for \(U\) at level \(M\). The small scales on \(U\) have a finite span
bound at level \(L\), so \(P\cap U\) is good at that level.

The compact set \(L\setminus d_1L\) avoids zero. A center outside \(L\) enters
\(L\) under iteration, and at its first entry belongs to this difference.
Goodness there and the finite set of values on \(L\) give a finite-dimensional
subspace \(W\) containing all \(v_L(x)\).

Finally, intersect any given open period subgroup with a compact open subgroup
to obtain such an \(L\). By `latticeCosetSpan`, evaluation on the original
invariant tests factors through \(W\). All restricted forms lie in the image of
the dual map, since they are pullbacks of coordinate projections. This proves
`HoweFinite`.
