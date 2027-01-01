# Lower arithmetic data for a total stable product expansion

Arthur, *The Endoscopic Classification of Representations*, §1.5,
pp. 45–46, (1.5.3)–(1.5.5) and Theorem 1.5.2, and Mok, *Endoscopic
Classification of Representations of Quasi-Split Unitary Groups*,
pp. 34–35, (2.5.1)–(2.5.8) and Theorem 2.5.2, classify the discrete
contribution for a fixed target. In comparing a simple datum with those
sums one must also control lower stable products. The implication here is
a derived step for such products on symmetric tests.

Fix successive Hecke transfers `A` and `D` and a radius `t`. For the
stable form `L` with level parts `U`, `ProjectedProducts` asks for a
single summable tensor expansion on all symmetric tests (`Total`) and
simultaneous level decompositions (`Displays`) on a spanning set `B`.
The latter include a finite set containing all relevant supports per test,
tags under the composite transfer, and symmetric spherical actions
separating different transferred classes.

Only tensor terms nonzero on some member of `B` need further data.
Each such pair has complementary degrees, compatible radii with squares
adding to `t ^ 2`, and a chain of matching Frobenius orbits with the
specified twisted blocks. Its two lower targets must satisfy the product
parity and determinant tests. Each lower source has stable support and
agrees with the given seed and cuspidal embedding after relabelling, as
in `LowerStable`.

`ProjectedProductsStatement` assumes standard charts away from finitely
many places, the opposite rule, nonnegative radius and a stable expansion
with class parts `W` for the same `L` and `U`. Under these hypotheses it
deduces `StableFactors` for `W` and the composite transfer. This supplies
an expansion for every transferred class on all symmetric tests. It does
not construct the original total expansion or establish lower stable
support independently.
