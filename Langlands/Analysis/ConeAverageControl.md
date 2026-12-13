# Finite seminorm bounds and loss of powers

This module gives an elementary real-variable argument for controlling averages near the vertex of a cone. It is used in the compact Cartan estimate to remove the power of the scale introduced by cutting away root walls and integrating by parts.

For an index set $I$ and a family $p_i$ of real functions on $A$, `Controlled p F` means that $F$ is bounded above by a nonnegative constant times a finite sum of $p_i$, allowing repeated indices. In the application these are Schwartz seminorms evaluated on the test function in $a\in A$. Monotonicity, precomposition and multiplication by nonnegative constants preserve control. When the $p_i$ are nonnegative, one can add controls by concatenating the two finite lists of indices and increasing both coefficients to a common bound. Induction gives `controlled_sum`.

`PowerBound p n H` means there is a controlled function $B$ such that $t^n|H(a,t)|\le B(a)$ for $0<t\le1$. Suppose $H$ and finitely many $D_j$ have a bound with exponent $n+1$ and
$$
\partial_t H(a,t)=2t\sum_j D_j(a,t).
$$
Then $s^n|\partial_s H(a,s)|\le 2\sum_j B_j(a)$, with $B_j$ the bounds for $D_j$. For $s\in[t,1]$ this bounds the derivative by $2t^{-n}\sum_j B_j(a)$. The segment estimate from the mean value theorem, applied in `power_loss_step`, bounds $t^n|H(a,t)|$ by $|H(a,1)|+2\sum_j B_j(a)$. This proves `PowerBound.step`. At exponent zero, continuity at zero lets one pass to the limit from the right in `PowerBound.at_zero`.
