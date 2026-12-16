# Cancellation in a sum over block orders

For a finite set $S$, distinct complex coordinates $z_i$ and pair factors
$w_{ij}$, `Chambers.chamberSum` is the sum over linear orders
$(i_1,\ldots,i_m)$ of $S$ of

$$
\frac{\prod_{k<l} w_{i_k i_l}}
     {\prod_{k<m}(z_{i_k}-z_{i_{k+1}})}.
$$

This description applies for $m>0$. The definition sums over the first index
and then recurses on the remaining indices. The empty chamber sum is zero.
The auxiliary sum `tail` includes an incoming denominator $a-z_{i_1}$ and
has empty value one.

`chamberSum_zero_of_split` proves vanishing if $S$ is partitioned into two
nonempty sets $U,V$ and the factors between the two parts in either direction
are all one. Thus `chamberSum_zero_of_separation` gives vanishing whenever a
nonconstant labeling of the blocks makes all factors between different labels
one.

## Partial fractions

Write $H_U(i)$ for the contribution of orders of $U$ starting at $i$, and
$T_U(a)$ for `tail`. By induction on the total cardinality, the contribution
of orders of the union starting at $i\in U$ is $H_U(i)T_V(z_i)$, using the
factorization of the tail after deleting $i$. The other part contributes the
symmetric expression. Consequently weighting the first index by $f$ gives

$$
\sum_{i\in U,\ j\in V}
\frac{f(i)-f(j)}{z_i-z_j} H_U(i)H_V(j).
$$

Taking $f(i)=1/(a-z_i)$ with $a$ distinct from all coordinates factors this
as $T_U(a)T_V(a)$ and proves the inductive assertion. Taking $f=1$ gives zero.

The motivation is the product over positive roots in Arthur, *The local
behaviour of weighted orbital integrals*, §5, (5.1), p. 244, and the vanishing
in §8, Lemma 8.2, p. 263, used by Mezo, *Comparisons of general linear groups
and their metaplectic coverings II*, §3, Lemma 3.2, pp. 530–531. The result is
a finite identity for the type A denominators and arbitrary complex pair
factors. It needs no assertion about limits of distributions.
