# Real exponential coordinates on positive weight spaces

Arthur, *The local behaviour of weighted orbital integrals*, p. 246,
uses exponentials of elements of the second and higher weight spaces
in the Rao integral. `RealRaoExponentialStatement` supplies a coordinate
result for that application. It adapts `RaoExponentialStatement` to
real rational points with their usual topology.

Let $G$ be a smooth affine real group and $\chi$ a cocharacter. Write
$W_1$ for the sum of the positive adjoint weight spaces. For every
injective real linear parametrization $i:\mathbb R^\alpha\to W_1$
with $\alpha$ finite, the statement gives a closed embedding
$E:\mathbb R^\alpha\to G(\mathbb R)$ uniquely specified by the matrix
exponential series for $i(x)$ in all finite-dimensional representations.
It sends zero to the identity and negation to inversion. Whenever
$i(y)=\operatorname{Ad}(q^{-1})i(x)$, one has
$E(y)=q^{-1}E(x)q$. Its image lies in the contracting subgroup for
$\chi$ and fills it if $i$ has range $W_1$.

In a representation of dimension $n$, the differential at $i(x)$
and the difference of the matrix of $E(x)$ from the identity both
have zero $n$-th power. Each matrix entry of $E(x)$ in this
representation is polynomial in the parameters.
