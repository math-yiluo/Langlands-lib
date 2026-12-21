# The translated cutoff on a Jordan orbit

For a number field $F$, `jordanPoint` is the principal point attached to $J_a=aI_2 n(1)$, expressed in the rational subgroup of the adelic points of the general linear group scheme. The comparison with the matrix embedding is `jordanPoint_val`.

The identification `mem_borelRationalImage_iff` follows from the standard parabolic of the two singleton blocks. Its simple-root index is empty, and on rational matrices its condition is upper triangularity. This makes it possible to verify `singleRationalFlag_jordan` by a calculation over $F$. If $y=xJ_ax^{-1}$ is upper triangular and the bottom row of $x$ is $(c,d)$, the last row of $yx=xJ_a$ gives $y_{22}c=ac$ and $y_{22}d=ac+ad$. If $c\ne0$ then $y_{22}=a$ and $ac=0$, a contradiction.

The theorem `eventually_jordan_window` applies the single-flag cutoff lemma to the translated base point of a norm-one matrix $x$. For each fixed translation $b$ and compact set $A$ of norm-one matrices, for all large $r$ and every $x$ with $x^{-1}J_a x\in A$, the class of $x$ belongs to `splitQuotientCutoff` exactly when `splitHeight` at `translatedBase` is at most $r$. The conjugate at the translated base belongs to the continuous image of $A$ obtained by changing coordinates and conjugating by the norm-one component of $b$. This gives uniformity in $x$.
