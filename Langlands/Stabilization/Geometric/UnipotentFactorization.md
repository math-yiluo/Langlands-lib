# A rational unipotent lift splits uniquely

`Langlands.Stabilization.Geometric.UnipotentFactorizationStatement` concerns
a `CoefficientCase.Enlargement` from $V$ to $S$. If the orbital basis
index of a rational orbit at $S$ is in the unipotent range, its orbital
class is the product of a unique pair $(c,k)$. Here $c$ is an orbital
class at $V$ with unipotent index, and $k$ is a bounded class modulo the
central torus at $S\setminus V$. Both contain the corresponding
restrictions of the point $s^{-1}x$, where $x$ is the rational
representative and $s$ its semisimple part.

Consequently each family `P` of `UnipotentLifts` at $S$ extends to exactly
one `SplitLifts` with underlying family equal to `P`. The representatives,
quotient measures and ratios to basis distributions remain unchanged.
The index type need not be finite. This conclusion gives no factorization
of measures or numerical identity of orbital integrals.

The statement is derived for the product of orbital classes in Arthur,
*A stable trace formula I. General expansions*, §2, pp. 30–33
(`arthur-stable-trace-formula-I`). The semisimple part belongs locally
to the embedded central torus. One can therefore work with the unipotent
factor at both sets of places. `UnipotentBoundedStatement` supplies the
boundedness needed in the definition of the smaller rational orbit and
the added class. The product rule on orbital classes and the injectivity
of the indexed product then determine the pair.
