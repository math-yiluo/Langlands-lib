# Finiteness from positive power trace identities

The regular weights of Flicker–Kazhdan, *Metaplectic correspondence* (1986), §15, include every positive multiple of a fixed regular weight. Along such a ray a bounded number of exponents gives a power sum. This module gives a criterion for the finiteness needed in the isolation argument of §§19–20, pp. 84–86, when the other factors give nonnegative integral weights. The proof uses convergence and positivity. It does not assume automorphic finiteness or prove the underlying trace comparison.

For $n>0$, let $x_i$ and $u$ be complex tuples of length $n$, allowing zero entries for padding. Let $c_i,b$ be natural numbers. `HasKPIntegralPowerTraces` requires, for every positive integer $k$, the convergent identity

$$
\sum_i c_i\sum_j x_{ij}^k=b\sum_j u_j^k.
$$

`weight_le` bounds the sum of $c_i$ over any finite set of indices with $c_i\ne 0$ and $x_i\ne 0$ by $bn$. Consequently `finite` shows that the whole set of such indices is finite.

## Proof

1. Write $d_i=\min(\|x_i\|_\infty,1)$. For $d_i>0$, apply `uniformPowerSumLowerBound` to $x_i/d_i$. For some $1\le k\le n$, the norm of the original power sum is at least $\varepsilon d_i^k\ge\varepsilon d_i^n$, with $\varepsilon>0$ depending only on $n$. Summing the norms for the first $n$ comparisons therefore gives summability of $c_i d_i^n$.
2. Only finitely many positive-weight rows have norm at least one, since each gives $c_i d_i^n\ge1$. On the remaining rows the weighted power sums tend to zero and for $k\ge n$ have norm bounded by $n c_i d_i^n$. Dominated convergence for series shows the difference between the source and the retained finite sum tends to zero.
3. In this finite difference, terms of modulus less than one tend to zero individually. For terms with bases of modulus at least one, `sum_pow_mul_eval_eq_zero_of_tendsto` makes their sum zero at every exponent, including zero. Hence the number of entries of modulus at least one, counted with the natural multiplicities, agrees on the two sides.
4. Scale all tuples by a common scalar. The identities still hold, and for any finite set of active indices the scalar can be chosen so each selected row contains at least one entry of modulus at least one. Its weight is therefore counted at least once. The source contributes at most $bn$ after every scaling. An infinite active set would contain a finite subset of size $bn+1$, contradicting the bound.
