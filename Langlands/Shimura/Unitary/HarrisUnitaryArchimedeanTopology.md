# Topology of the Harris unitary archimedean charts

Let `D : CentralSimpleUnitaryData E F A n` be a central simple unitary datum with totally real field `E` and quadratic totally complex extension `F`. A choice `C` of `HarrisSignatureCharts` identifies the real unitary group with the product of the matrix unitary groups at the real embeddings of `E`. The formulas are defined for all `n : ℕ`. For `n ≥ 1` the distinguished factor is `U(n−1,1)` with compact factor `K₁ = U(n−1) × U(1)`. It is noncompact for `n ≥ 2`. The other factors are `U(n)`, and for `n = 0` every factor is trivial.

## Declarations

- `unitaryArchimedeanChartContinuousEquiv` equips `unitaryArchimedeanChartEquiv` with continuity in both directions. The scheme points over the actual real completion of `ℚ` carry their regular-function evaluation topology. The matrix group carries its subspace topology inside the units of the matrix product.
- `unitaryInfiniteChartContinuousEquiv` identifies the infinite adelic point group of `D.rationalUnitaryGroupScheme` with the same matrix group by evaluating at the unique infinite place of `ℚ` and applying the completion chart.
- `ofInfinite_unitaryInfiniteChartContinuousEquiv_symm` identifies two adelic insertions of a point in the matrix chart. Inserting its inverse image in the infinite factor agrees with `unitaryArchimedeanAdelic`.

## Derivation

The algebra equivalence `realMatrixEquiv` and its inverse are continuous by the real module topologies on the scalar extension of `A` and on the finite product of matrix algebras. This makes their maps on units and their restrictions to the unitary subgroups continuous. The canonical point comparison `unitaryAffinePointsContinuousEquiv` supplies the chart from affine points over `ℝ` to the unitary subgroup in the scalar extension. The isomorphism `AdelicWeilRestriction.realRatCompletion` and its inverse induce continuous maps on affine points by `GroupScheme.continuous_affinePointMap`. Their composite with the unitary and matrix charts gives the topological version of the algebraic chart from `HarrisUnitaryArchimedeanPair`.

The infinite adelic point group is a topological product of completion point groups by `InfiniteAdelicGroupPoints.completions`. Here the index is a singleton, so evaluation is itself a topological group isomorphism. The insertion identity follows by adelic point extensionality. Both insertions have the same coordinate at the real place by construction and the identity coordinate at each finite place.
