# Detection by the diagonal expansion

`seriesEval_detect` shows that a functional with zero series evaluation vanishes.
This is an internal consequence of the matrix expression for the series in
`CartierSeriesEvaluation`. It uses the same hypotheses, including Witt summation
and elementwise $p$-power torsion.

First suppose all entries with both indices positive vanish. A partial sum can
then be written as a single consecutive block. At position zero the terms add
in the series ring, since the inclusion `atHead` is additive by the length-one
Witt addition formula. At positions $j>0$ the block just has the corresponding
first-row term. For fixed $i,j$, take a sufficiently long block that already
has the limiting coefficient of $X^{1/p^i}$ in position $j$. For $j=0$ this
recovers the first column by strict decrease of the exponents. For $i=0$ and
$j>0$ it recovers the first row. Thus a zero limit forces the whole matrix to
vanish (`cut_one_vanish`).

Induct on $n$ such that $p^n x=0$. The induction hypothesis at $FVx=px$ gives
the zero matrix there. Its entries are the $p$-th powers of the entries at
$x$ with both indices shifted by one. This proves the required vanishing off
the axes, so the block argument gives the zero matrix at $x$. Finally the
central diagonal reads off all coordinates of $u(x)$.
