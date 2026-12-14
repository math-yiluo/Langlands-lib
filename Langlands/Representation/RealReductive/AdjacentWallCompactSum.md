# The compact Weyl sum on a split tube

Let $N$ be the compact normal `inverseCayleyNormal` and $T$ the inclusion `inverseCayleyTangent` of the root kernel. For two positive systems $A,B$ on the compact inverse Cayley Cartan and a compact logarithm $y$, `compactWallJumpSum` denotes

$$
 J(y) = \sum_j \det(j)\left(
 [\operatorname{Im}(j(2\rho(A)))(N)<0] - [\operatorname{Im}(j(2\rho(B)))(N)<0]
 \right) \exp((j\lambda)(y)).
$$

Here the indices run over the compact Weyl group, with action `discreteSeriesWeylRate`. Brackets represent indicators. For the two limits and wall point of `adjacentLimitWall`, take $A=S\cup\{\beta\}$ and $B=S\cup\{-\beta\}$. Then `adjacentLimitWall_compact` gives the split denominator times the sum of the two trace densities at $b\exp(z+tH)$ as

$$
 2\frac{iD'_{\mathrm{split}}(0)}{D'_{A,\mathrm{sym}}(x)}(-1)^q J(x+Tz).
$$

The derivatives are those used by `symmetricSplitWallCoefficient` at the wall with compact logarithm $x$, and $q$ is half the difference of the real dimensions of the noncompact space and the Lie algebra of the split component, with natural number arithmetic. The formula holds for all positive $t$ and all sufficiently small $z$ under the same connectedness and regularity hypotheses as `adjacentLimitWall`.

The proof applies `adjacentWallCoefficient_sum` to the tangential expansion. For each compact Weyl index there is a unique split index acting compatibly on all parameters, by `existsUnique_wallWeylAction` using regularity at twice the half sum of $A$. The equality `IsWallWeylAction.coordinates` follows by evaluating `wallCayleyRate_chart` with the tangent and normal identities of `InverseCayleySliceWeights`. It identifies both selector tests and the phase at $x+Tz$. Expanding `wallActionSign` and interchanging finite sums now counts each compact index exactly once, giving `wallJump_sum_eq_compact` and the stated result.
