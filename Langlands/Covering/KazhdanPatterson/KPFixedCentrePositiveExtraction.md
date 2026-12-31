# Positive normalization after spectral extraction

`IsKPPositiveScale p q` means that $q=sp$ for some real $s>0$. The relation
is symmetric, transitive and compatible with products. It relates zero only
to zero. This is a way to track the sign of a quotient of normalizations
before cancelling the common nonzero factor.

This module refines the internal power extraction in `KPTracePowerValues`
and `KPTracePowerCompressions`. Suppose that the moment comparison for every
finite test $x$ has coefficients $p A(x)$ on the linear side and $q B(x,i)$
on the covering side, with $p\ne 0$ and $q=sp$ as above.
`KPTracePowerValues.extract_at` uses `isolate` at any nonzero spectral
value $z$ of nonzero linear multiplicity $m(z)$. Dividing first by $p$ and
then by $m(z)$ gives

$$ A(x)=\sum_i n_i(z)\frac{s}{m(z)}B(x,i). $$

Here $n_i(z)$ is the covering multiplicity and the sum is a `HasSum`.
The scalar $s/m(z)$ is strictly positive. `extract_positive` chooses such
a $z$ from a nonzero linear moment, independently of $x$.

`KPTraceCoverData.PowerCompressions.extract_positive` applies this result to
compression sums. The two archimedean trace factors have strictly positive
normalizations $a,b$. Thus $pa$ and $qb$ are related by a positive scale,
and $pa$ is nonzero. Substituting the power trace formulas in the sums gives
the required moment comparison on a common spectral bound. This argument
assumes the positive relation between the original $p,q$.
