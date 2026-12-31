# Recovering a small argument from powers of its exponential

`exponentialAlgebra` proves `ExponentialAlgebraStatement`. Every subalgebra
is closed since the ambient algebra is finite-dimensional over a proper field.
Consequently the exponential series and all powers of its sum lie in $F[x]$.

For the other inclusion set $S=F[(\exp x)^n]$. As in
`UnitConjugation.ExponentialConjugacy`, the natural numbers lie in the compact
closed unit ball of $F$. Take a convergent subsequence of the sequence of
natural numbers in this ball. Its indices increase strictly, so the difference
$p$ between two consecutive indices is positive. The Cauchy criterion gives
$|p|<1$ for a sufficiently late pair. In characteristic zero
$t_k=np^k$ tends to zero through nonzero scalars. The integer power formula
`exp_nat_smul_of_mem_eball` gives

$$
 \exp(t_k x)=((\exp x)^n)^{p^k}.
$$

The slopes $(\exp(t_kx)-1)/t_k$ lie in $S$ since it contains $1$ and is
closed under multiplication by scalars. The series has positive radius,
so differentiating the exponential along $x$ at zero shows that the slopes
tend to $x$. Closedness gives $x\in S$.

Finally left multiplication gives an injective algebra homomorphism and
preserves minimal polynomials. Over a characteristic-zero field separability
of these polynomials is equivalent to squarefreeness. A squarefree minimal
polynomial makes the left multiplication operator semisimple. Each polynomial
in that operator is again semisimple, hence has squarefree minimal polynomial.
Every element of a singly generated subalgebra is a polynomial in its
generator, even when the ambient algebra is noncommutative. Thus each of
the two inclusions transfers separability in one direction.
