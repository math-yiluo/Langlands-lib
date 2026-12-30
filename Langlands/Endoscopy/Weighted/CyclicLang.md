# Integral Lang descent around a cycle

For a closed point of degree $d=n+1$, the geometric factors have cyclic Frobenius with a return map. This module gives the group calculation for this situation. Take a group $G$ with endomorphism $f$ stabilizing $K\subset G$. On $G^d$ use the shift

$$
 F(x)_0=f(x_n),\qquad F(x)_{i+1}=x_i.
$$

This is `CyclicTwists.rotate`. For invertible $f$ it agrees with `groupShift` in `CyclicTwists`. Bijectivity of $f$ and reflection of integral membership by $f$ each transfer to the shift.

Assume every $a\in K$ admits $b\in K$ with $a f(b)=b$. Then `LangSubgroup.cycle` uses $K^d$ as its integral subgroup. To solve $a F(x)=x$ in that subgroup, put $p_0=1$ and $p_{i+1}=a_{i+1}p_i$. All partial products belong to $K$. Solve

$$
 (a_0 f(p_n)) f(b)=b
$$

in $K$ and set $x_i=p_i b$. The return equation holds by construction and all the other equations follow from the recursion. This proof works for noncommutative $G$ and also for $n=0$.

The fixed subgroup of $K^d$ consists of constant tuples from $K^f$. Thus the diagonal map and each coordinate projection descend to the quotients by the fixed integral subgroups. Projection retracts the diagonal. Finally `stabilizes_diagonal` shows that a tuple stabilizing a diagonal coset must be constant, with common entry stabilizing the original coset. Indeed, for a representative $b$ the conjugates $b^{-1}g_i b$ form a tuple in the fixed integral subgroup. They are therefore constant, and cancellation gives the assertion for the $g_i$.
