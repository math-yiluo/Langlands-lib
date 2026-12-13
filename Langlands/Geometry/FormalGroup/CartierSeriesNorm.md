# Sums of weighted extensions

`weightedExtension` extends the coefficients of a truncated series from $k$
to $K$ by a specified algebra map and scales it using a compatible family of
roots. Given a finite list of such families $s_t$, assume
$\sum_t [s_t(i)]=0$ in $W(K)$ for every $i$. Then `seriesEval_norm` shows that
the sum of the resulting full covectors for a fixed series evaluation is zero.
Both fields are perfect of characteristic $p$, and the result assumes the
Witt summation statement over each. This derives the vanishing needed for the
prime-to-$p$ norm argument in the diagonal approach to Fontaine's Cartier
pairing (*Groupes p-divisibles sur les corps locaux*, Chapter III §5.2).

For a diagonal starting at $(i,j)$, represent the field covector in a finite
window ending at $m$. In the reversed Witt window of the lift, scaling multiplies
by the image of $[s_t(i+m)]$. Summing before reversal therefore gives zero for
each diagonal, and hence for each partial sum.

To pass to the limit, multiply row $i$ of the extended matrix by $s_t(i)$.
The quadrant of vanishing is unchanged, so both sequences of diagonal sums
converge over $K$. Their combined partial sums are the weighted extensions of
the original ones by the monomial coefficient formula. Eventual values of
each coefficient identify their limit with the weighted extension of the
original evaluation. Adding the finitely many witnessing families now shows
that the sum of the limits vanishes.
