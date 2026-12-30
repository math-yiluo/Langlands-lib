# Integral test vectors for a periodic family

`IsKPCyclotomicTrace.mem_integral_span` is a linear algebra consequence of
`IsKPCyclotomicTrace`. Let $n>1$ and let $f(k)$ be vectors in a complex vector
space. Suppose that for each linear functional $\chi_i$ in a given family,
$\chi_i(f(k))$ is a sum of $k$-th powers of $n$-th roots of unity with fixed
nonnegative integer multiplicities. Then $f(1)$ is in the complex span of
vectors $x$ satisfying both of the following conditions.

* $x$ lies in the complex span of the $f(k)$ with $0\le k<n$ and $(k,n)=1$.
* Every $\chi_i(x)$ is an integer.

The family need not be finite. The restriction to coprime exponents lets one
retain a support condition known only for these powers of a periodic coset.

## Proof

Choose a primitive root $\zeta$ in the cyclotomic field $K$ and an embedding
$\iota$ into the complex numbers. For every embedding $\sigma$, choose the
unique exponent $k_\sigma$ in the indicated range such that
$\sigma(\zeta)=\iota(\zeta)^{k_\sigma}$. Primitivity gives coprimality.
Writing the roots for $\chi_i$ as powers of $\iota(\zeta)$ and taking the
same powers of $\zeta$ with their multiplicities gives an algebraic integer
$a_i$ in $K$ whose image by $\sigma$ is $\chi_i(f(k_\sigma))$.

Thus $F_j=\sum_\sigma \sigma(\zeta)^j f(k_\sigma)$ has value
$\operatorname{Tr}_{K/\mathbb Q}(\zeta^j a_i)$ under $\chi_i$. This rational
number is integral over $\mathbb Z$, so it is an integer. By the geometric
sum formula, $\sum_{j=0}^{n-1}\iota(\zeta)^{-j}F_j=n f(1)$. Indeed, the only
embedding with the same image of $\zeta$ as $\iota$ is $\iota$ itself,
since $\zeta$ generates $K$, and its exponent is one. Dividing by $n$ gives
the claim.
