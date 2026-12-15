# Uniform bound for regular character root sums

Let $F$ be a characteristic-zero nonarchimedean local field, $n>0$, and $\pi$ an irreducible square-integrable representation of $\mathrm{GL}_r(F)$ on a complex vector space in `Type`. The theorem `kpRegularRootBound` proves `KPRegularRootBoundStatement`. There is a nonnegative real $B$ such that for every regular semisimple $y$, character values $b(t)$ of $\pi$ at the roots $t^n=y$, and weights $z(t)$ of absolute value one there,

$$
\left|\sum_{t^n=y}\Delta(t)b(t)z(t)\right|\le B.
$$

Here $\Delta$ is `kpWeylDiscriminantFactor`. This estimate for the numerator of the character transfer formula is a consequence of the ordinary square-integrable character bound and elementary linear algebra.

Over any field `kpRegularRootCard` proves that the root set is finite with at most $n^r$ elements. Diagonalize $y$ over an algebraic closure using `WeylTorus.exists_mul_eq_diagonal_mul`. Each root commutes with $y$ and is therefore diagonal in the same basis since the eigenvalues are distinct. Its diagonal entries determine it and belong to the respective finite sets of scalar roots, each of cardinality at most $n$.

By `kpRegular_of_regular_pow` each root is regular semisimple. The estimate `BaseChange.squareIntegrableCharacterDiscriminantBound` bounds $\Delta(t)|b(t)|$ uniformly by a constant $C$. The triangle inequality and the root count give $B=n^r\max(C,0)$.
