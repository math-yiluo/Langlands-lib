# A final block of size two

For positive $k$, `realPairShape k` orders a decomposition of $k+2$ into
$k$ and $2$. `realPairLevi k` gives the continuous group isomorphism from
$\mathrm{GL}_k(\mathbb R)\times\mathrm{GL}_2(\mathbb R)$ to this Levi by
inverting evaluation at the two indices. `realPairBlock y v` is its image
in the ambient group. Multiplication, inversion and powers are componentwise.
The characteristic polynomial is the product of the two characteristic
polynomials by `BaseChange.charpoly_leviEmbedding`, so regular semisimplicity
implies regular semisimplicity of both blocks.

`RealSpinBlockStep k c` is the following internal reduction condition for
an Abel pair. Keep $y$ fixed and let $v$ be a complex scalar matrix of size
two with nonzero upper right entry and nonzero trace. Require the ambient
block matrix and its square to be regular semisimple. Suppose that replacing
$v$ by any positive diagonal with distinct entries outside a fixed finite
set gives a regular semisimple matrix with regular semisimple square and
matching with sign $s$. The required conclusion is matching for the original
matrix with sign $s$ times `realSpinSignTwo v`.

`RealSpinBlockStep.pairStep` proves sufficiency for `RealSpinPairStep`.
The characteristic polynomial factorization determines the degree $k$ of
the first factor. `BaseChange.exists_twoBlock_of_charpoly_mul` supplies the
first block with this polynomial. For $w=a+ib$ use the second block
$\left(\begin{smallmatrix}a&b\\-b&a\end{smallmatrix}\right)$, with
determinant $a^2+b^2$ and trace $2a$. Its sign is the sign of $a$. Equality
of separable characteristic polynomials gives conjugacy, and the positive
replacements have the prescribed linear factors by direct calculation.
`kpTraceArchPowers_of_blockStep` combines this implication with the induction
in `KPTracePairReduction`.
