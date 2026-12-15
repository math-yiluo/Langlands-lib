# Evaluation determinants on a component

Let $b$ be a basis of $M$ over $L$. Given additive functionals $f_j$ on $J\otimes_{\mathbb Q}M$, `CrystalPeriod.evalMatrix` has entries $f_j(z(1\otimes b_i))$. Suppose each functional evaluates the two scalar actions by embeddings $\iota$ of $J$ and $\alpha$ of $L$. Then multiplication by $z$ changes the determinant by the component norm at $(\iota,\alpha)$. The proof of `evalMatrix_det` expands an elementary tensor in the base change of $b$, which gives the transpose of the multiplication matrix acting on the left. Additivity extends this to all $z$.

For `evalMatrix_frobenius` the columns come from evaluation on integral Witt bases. Let $A_0,A_1$ denote the untwisted matrices in the source and target bases. The Frobenius law assumed there gives $\sigma A_0=A_1(z)P$, where $P$ is the matrix of the integral semilinear map. Nonvanishing of $\det A_0$ guarantees all factors have nonzero determinant. Taking orders and using Frobenius invariance gives
\[
  v(\det A_0)=v(N_{\iota,\alpha}(z))+v(\det A_1)+v(\det P).
\]

`det_eigenBlocks` subtracts a scalar multiple of the first block row from the second to compute the full determinant when one includes the multiples of the basis by a quadratic generator. If the two eigenvalues have distinct reductions, their difference contributes zero to the order. `wittOrder_eigenBlocks` then recovers nonvanishing on both components and the sum of their orders from a nonzero full determinant. These identities are linear algebra for comparing Frobenius and pairing determinants on a CM component.
