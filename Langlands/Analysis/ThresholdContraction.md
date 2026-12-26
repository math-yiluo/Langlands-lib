# A contraction between two ordered spectral families

Let $I,J$ be finite. Write $T_j x=\sum_i x_i w_{ji}$ with $w_{ji}$ in a complex normed space. `HasThresholdContraction` requires

$$
 \sum_j\|T_j x\|^2\le\sum_i|x_i|^2,\qquad
 w_{ji}\ne 0\implies s_i<q_j.
$$

This condition arises when a tail is split into orthogonal components with boundary eigenvalues $q_j$. A decaying mode of rate $d>0$ from a row of eigenvalue $s_i$ has $q_j=s_i+d^2$. One row may have components at several thresholds.

`weighted_le` uses arbitrary real weights $a_i,b_j$ such that $b_j\le a_i$ whenever $w_{ji}\ne0$. With $u_+=\max(u,0)$ it gives

$$
 \sum_j (b_j)_+\|T_j x\|^2\le \sum_i(a_i)_+ |x_i|^2.
$$

Indeed for $t>0$ the rows with $b_j\ge t$ depend only on those $x_i$ with $a_i\ge t$. Apply contractivity to this restricted input and integrate in $t$.

`weighted_lt` specializes to $b_j=R-q_j$ for $R>s_i$ for all $i$. For each $i$ take $a_i$ to be the maximum of zero and the weights of all rows seeing that column. Finiteness gives $a_i<R-s_i$. For $x\ne0$ this proves

$$
 \sum_j(R-q_j)\|T_j x\|^2<\sum_i(R-s_i)|x_i|^2.
$$

The proof uses neither an upper bound on the $q_j$ nor a uniform lower bound on the gaps $q_j-s_i$.
