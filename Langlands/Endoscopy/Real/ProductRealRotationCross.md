# The denominator for two sign blocks

For nonzero complex coordinates $t$ on a finite linearly ordered type write $x_i=t_i+t_i^{-1}$. Given signs $u$ let $I_+$ and $I_-$ be the two ordered subtypes. In `SignBlock` define `delta`, `shuffle` and `cross` by

$$
 D(t)=\prod_{i<j}(x_j-x_i),\qquad
 S(u)=\prod_{i\in I_+,\,j\in I_-}\begin{cases}1&i<j,\\-1&i>j,\end{cases}
 \qquad X(u,t)=\prod_{i\in I_+,\,j\in I_-}(x_j-x_i).
$$

The subtypes are disjoint. With $D_+$ and $D_-$ computed in their inherited orders, `delta_blocks` proves

$$
 D(t)=D_+(t)D_-(t)S(u)X(u,t).
$$

Split the product over ordered pairs into four parts using `Fintype.prod_subtype_mul_prod_subtype` on each axis. Interchange the two indices in one mixed product. For a positive $i$ and a negative $j$, the two resulting factors together give $x_j-x_i$ when $i<j$ and its negative otherwise. This yields exactly the indicated shuffle sign. Its square is one.

## The quotient

`SignBlock.ratio` divides a [parity alternant](ProductRealRotationDeterminant.md) by $D$ on the same index set. Define `ratioSum` by the same two products as in [the block numerator](ProductRealRotationBlocks.md), using these ratios in place of the alternants. With $L_d,R_d$ denoting the two block numerators for flip product $d$, this gives

$$
 Q_d(u,k,t)=\frac{L_1}{D_+}\frac{R_d}{D_-}+\frac{L_{-1}}{D_+}\frac{R_{-d}}{D_-}.
$$

`blockSum_div_delta` gives $S(u)Q_d(u,k,t)/X(u,t)$ for the block sum divided by $D(t)$. It distributes division by the internal factors and uses $S(u)^{-1}=S(u)$.

In even degree $D$ is the [Cartan denominator](ProductRealDenominator.md) by the Vandermonde determinant formula. Permuting by $p$ therefore gives $D(t\circ p)=\operatorname{sgn}(p)D(t)$ by `denominator_act`. The sign cancels the permutation sign in `Chamber.placedBlocks`. Thus `Chamber.placedBlocks_div` gives

$$
 \frac{\mathrm{placedBlocks}}{D(t)}=
 S(u)\frac{Q_d(u,k,t\circ p)}{X(u,t\circ p)}
$$

with the chamber signs and weights, $d$ the flip product of the chosen move and $s.\mathrm{NO}=2(m+1)$. These algebraic identities use Lean's total division. For actual character evaluations, `block_denominators_ne` shows that nonvanishing of $D(t)$ implies nonvanishing of both internal denominators and the cross product after any permutation, by the factorization above.
