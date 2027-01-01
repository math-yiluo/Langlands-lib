# Counting the terms of a rational torus sum

`Langlands.Global.IdealCount.torusIdealSum` proves `TorusIdealSumStatement`.
The argument combines the mixed embedding description of the ideal lattice
with the packing estimate `count_le` from `WeightedIdealCountProof`.

## One tuple of fractional ideals

Write $W_i=x_i\overline B(1,r_i)$ and $D=\prod_i x_i^{[K_i:\mathbb Q]}$.
Because $x_i>0$, a zero in $W_i$ would give a zero in $\overline B(1,r_i)$.
The vector $1$ has supremum norm one and $r_i<1$, excluding this possibility.
Each intersection $A_i=W_i\cap\sigma_i(I_i)$ is finite by boundedness and
the discreteness and closedness of the ideal lattice in mixed space.

On rational tuples satisfying the window and ideal conditions, coordinatewise
mixed embedding gives a bijection onto $\prod_i A_i$. Injectivity holds in
each coordinate. Every lattice vector in the window comes from an ideal
element, which is nonzero by the preceding argument and so defines a unit
of the field. Thus the sum of the constant $b/D$ on this subset, extended
by zero to the whole torus, equals
$$
\frac{b}{D}\prod_i \# A_i = b\prod_i \operatorname{count}(I_i,r_i,x_i).
$$

## Exchange of summations

Let $f(a,t)$ be this summand for the ideals $I_{ai}$ and $b=c_a$.
Since $D>0$, the absolute value has the same formula with $b=|c_a|$.
The one-tuple identity and `count_le` give
$$
\sum_t |f(a,t)| \le
\left(\prod_i 9^{[K_i:\mathbb Q]}\right)
\left|c_a\prod_i (N I_{ai})^{-1}\right|.
$$
The right side is summable in $a$ by hypothesis. The nonnegative product
series criterion `summable_prod_of_nonneg` therefore gives absolute
summability on pairs. We can interchange the sums. Summing first over $a$
gives `idealProfile` divided by $D$ inside the windows and zero outside.
Summing first over $t$ gives the asserted weighted ideal counts. The proof
also obtains summability of the outer torus series from that on pairs.
