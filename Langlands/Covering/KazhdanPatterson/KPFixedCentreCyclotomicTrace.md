# Finite support from summability at coprime powers

For a positive integer $n$, `IsKPCyclotomicTrace` describes a power trace
$t(k)=\sum_{z\in S}m_z z^k$ with $S$ a finite set of complex $n$th roots
of unity and $m_z$ natural numbers. This condition is useful when a test
acts on a finite-dimensional fixed space through an element of finite
order modulo scalars. The argument is an elementary way of obtaining a
finite set of contributing indices from a family of convergent series.

* `of_end` supplies the power traces of any complex endomorphism $A$ with
  $A^n=1$. Apply the power trace formula in a basis and count roots of
  the characteristic polynomial. Acting on an eigenvector shows that
  each eigenvalue has $n$th power one.
* `exists_large` treats $t(1)\ne0$. Express every $z$ as a power of the
  image of a primitive root in the cyclotomic field. The same expression
  for $t(1)$ in this field gives a nonzero algebraic integer. By
  `NumberField.exists_conjugate_one_le_norm` it has a complex embedding
  with absolute value at least one. This embedding changes the primitive
  root by a power $k$ coprime to $n$, $0\le k<n$, hence $|t(k)|\ge1$.
* `finite` considers arbitrary families $t_i$ with this same $n$ and
  coefficients $c_i$ whose nonzero norms are bounded below by $b>0$.
  Suppose $\sum_i c_i t_i(k)$ is summable for each coprime exponent in
  the indicated range. Outside a single finite set the summands have
  norm less than $b$ for all these exponents simultaneously. Thus
  $c_i t_i(1)=0$ there. There is no dimension bound.
* `finite_of_scalar_pow` allows $A_i^n=z\,1$ with the same nonzero
  scalar for all $i$. Divide each $A_i$ by one chosen $n$th root of $z$.
  This rescales each series by a constant and preserves its summability,
  so the preceding argument applies.
