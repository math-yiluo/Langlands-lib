# Separation by products of Hilbert-space tests

Let \((X_i,\mu_i)\) be a nonempty finite family of sigma-finite measure
spaces and let \(S_i\subseteq L^2(X_i,\mu_i;\mathbb C)\). Write \(K_i\) for the
closed complex linear span of \(S_i\).
`Langlands.FiniteProductL2SliceSeparationStatement` says that
\(f\in L^2(\prod_i X_i,\bigotimes_i\mu_i;\mathbb C)\) is zero if both conditions
hold.

- For each \(i\), the slice of \(f\) along the \(i\)-th coordinate agrees
  \(\mu_i\)-almost everywhere with an element of \(K_i\) for almost every
  choice of the other coordinates.
- For every tuple \(v_i\in S_i\), the inner product of \(f\) with
  \(x\mapsto\prod_i v_i(x_i)\) is zero.

`Langlands.l2SeparatedProduct` realizes this product as a continuous
multilinear map. The product integral of its squared norm is the product of
the squared \(L^2\) norms of the factors, by Tonelli and Fubini.

`Langlands.finiteProductL2SliceSeparation` extends the vanishing to products
of elements of the \(K_i\). It first varies each factor linearly and then
uses the closure of a product of the spans and continuity of the pairing.
Fubini separates each coordinate integral from the product of the other
factors. In that integral, the slice hypothesis makes the pairing invariant
under orthogonal projection of the test factor onto \(K_i\). Projecting all
the factors therefore gives vanishing against arbitrary products of
\(L^2\) functions.

Taking each test factor to be the indicator of a measurable set of finite
measure gives zero integral over the resulting box. On each box of a
sigma-finite exhaustion, the restricted \(L^2\) function is integrable.
Its indefinite integral defines a complex vector measure that is zero on the
generating system of measurable boxes. Uniqueness of this vector measure and
its density gives almost-everywhere vanishing on each box of the exhaustion.

This is a derived Hilbert-space lemma from the product measure formula,
Fubini's theorem, and the defining property of orthogonal projection. It
applies when one has separate closed subspace constraints along the factors
of a product, as for the cuspidal subspaces of the block Levi factors.
