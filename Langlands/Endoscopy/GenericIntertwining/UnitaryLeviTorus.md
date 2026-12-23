# General linear intervals of a tempered unitary Levi parameter

Let $D/F$ be a quadratic extension in the common closure, identified with the p-adic field $E$ as in `QuasiSplitUnitary.IsTemperedLeviParameter`. Assume this predicate for the inducing representation $\pi$ and its family $X$ of weight parameters, using the Artin normalization of a full general linear correspondence over $E$. Fix a realization of the standard unitary frame, a normalized reciprocity family, a lift $x$ of $-1$ in $W_F$, and $s$ outside $H=W_D$.

`UnitaryLeviTorusStatement` gives a character $t$ on the absolute diagonal lattice extending arbitrary prescribed values on the middle axes. On the split centre it satisfies $\pi(y(-1))v=t(y)v$ for every cocharacter $y$ and every vector $v$.

Write $j^*$ for the reversed position. `UnitaryBlocks.IntervalDiagonals` specifies indexed triangular diagonals on both weights of each general linear interval. For its initial weight the indices are the initial positions, and for the negative weight they are the corresponding reversed positions. In these terms the character gives the following diagonal values.

* If $x\in H$, the values for $X$ at $x$ are $t(e_j)$ and those at $sxs^{-1}$ are $t(-e_{j^*})$.
* If $x\notin H$, the values at $x^2$ are $t(e_j-e_{j^*})$. On these intervals $t(e_{j^*})=t(e_j)^{-1}$.

The Deligne coordinate in these evaluations is the identity. The assertion specifies no diagonal for the zero weight. The freedom on the middle axes leaves room for its separate calculation.

This is the unitary general linear calculation for the lift comparison in AGIKMS, Appendix A.6, Lemma A.6.1. It combines the two representatives of quadratic transfer with the diagonal coordinates of a parameter and its conjugate dual, and the general linear central character identity on the tensor inducing model.
