# Block determinant modulo powers of idele classes

For a projection $p:G\to\mathrm{GL}_r(\mathbb A_K)$, `blockPowerClass`
sends $x$ to the idele class of $\det(p(x))$ modulo $n$th powers.

Suppose $r>0$ and $\sigma$ lifts the rational diagonal map. The kernel
is the join of `blockAutomorphicSubgroup` and the subgroup defined by
$\det(p(x))\in (\mathbb A_K^\times)^n$. Indeed the generators of the split
centre lift are powers, and rational determinants are principal ideles.
Conversely, for an element of the kernel, choose an idele $b$ representing an
$n$th root of its determinant class. The determinant divided by $b^n$ comes
from a rational scalar $a$. Choose a rational matrix of determinant $a$ and
remove its lift on the left. The remainder belongs to the power subgroup.

For $n>0$ and continuous $p$, `ideleClassPowerQuotientProfinite_proof`
gives Hausdorffness of the target, so this kernel is closed. Separately,
when $G$ is sigma-compact, the ideles are Hausdorff and the projected
determinant $d$ is continuous and surjective, the power subgroup is
sigma-compact. It is the first projection of the closed set of pairs
$(x,y)$ in $G^2$ satisfying $d(y)^n=d(x)$. These internal lemmas give
topological conditions for choosing power-adapted representatives.
