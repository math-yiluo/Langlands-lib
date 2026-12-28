# Tests that isolate a split centralizer class

Fix regular diagonal matrices $X=D(a,b)$ and $Z=D(c,d)$. The symmetric sum

$$
 A(p,s)=\psi(ap+bs)+\psi(bp+as)
$$

is locally constant by local constancy of the bicharacter of the dot product.
`eventually_split` from [SplitMatrixSplit](SplitMatrixSplit.md) gives a
neighborhood of $Z$ in which every matrix is conjugate to $D(p,s)$ with
$p\ne s$ and $A(p,s)=A(c,d)$. Intersect this neighborhood with one where
$P.\mathrm{iHat}(X,\cdot)$ is constant by `Kernel.IsKernel.locallyConstant`.

`small_test` translates a sufficiently small compact open additive subgroup to
obtain a compact open neighborhood contained in this intersection. Its indicator
is a nonnegative Schwartz–Bruhat test of nonzero integral since the self-dual
ambient measure is Haar.

If $J(y,f)\ne0$, [the orbit of $y$ meets the test](SplitMatrixMass.md).
Conjugacy invariance fixes $P.\mathrm{iHat}(X,y)$ at its value at $Z$, and
composition of conjugations identifies the stabilizer of $y$ with a conjugate
of the diagonal torus. For $y=D(p,s)$, the two diagonal entries are determined
up to order by the orbit. Since $A$ is symmetric, $A(p,s)=A(c,d)$. These are
the three localization properties in `local_test`.
