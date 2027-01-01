# Absolute convergence from first-order lower bounds

`Langlands.Global.IdealCount.shellDeviation` proves `ShellDeviationStatement`.
At one index write $P$ for the shell mass, $p=P(0)=\prod_i(1-q_i)$,
$s=\sum_i q_i$, and $B$ for a uniform bound on the number of coordinates.
Work outside the exceptional finite set.

By induction on the coordinates, $1-s\le p\le 1$. Each first shell has
mass $P(e_i)=q_i p$. Put $f(b)=\min(H(b),1)P(b)$. The lower bounds imply
$f(0)=p$ and $f(e_i)\ge q_i p-t^2$. These vectors are distinct, and the
sum of $f$ converges by comparison with $P$, whose total mass is one by
`valuationShell`. Keeping just these terms gives

$$
 \sum_b f(b)\ge p(1+s)-Bt^2
 \ge 1-s^2-Bt^2\ge 1-(B^2+B)t^2.
$$

The absolute deviation is therefore

$$
 \sum_b |H(b)-1|P(b)=m+1-2\sum_b f(b)
 \le m-1+2(B^2+B)t^2.
$$

For the global estimate, apply the real logarithm to the finite partial
products of the positive masses. Continuity at their nonzero limit gives
unconditional summability of $\log m_v$, hence also absolute summability.
Exponentiation shows $m_v\to 1$ along the cofinite filter. Where $m_v\le2$,

$$
 m_v-1=m_v(1-m_v^{-1})\le m_v\log m_v\le 2|\log m_v|.
$$

Together with summability of $t_v^2$ this supplies the required summable
majorant away from finitely many indices.
