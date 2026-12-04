# The constant-field comparison and additivity of geometric genus

`curveGeometricGenusComponents` uses the
normalization comparison over an algebraically closed field. The geometric
genus is the arithmetic genus of the componentwise normalization of the
reduced geometric curve. Partitioning those components by their original
components gives additivity. The arithmetic genus of the reduced extension is
bounded by the arithmetic genus over the constants multiplied by the dimension
of the reduced scalar algebra. This dimension is strictly smaller than the
constant-field degree in the inseparable case.

For equality with separable constants, the regular rational point gives
geometric integrality over the constant field. The extension to the algebraic
closure of the original field therefore splits into disjoint integral opens.
The reduced curve has the original arithmetic genus by flat base change.
Additivity and the normalization inequalities on the opens force equality in
each one. The integral equality criterion gives smoothness on the opens, and
faithfully flat descent gives smoothness over the original field.

The comparison implements the genus argument of
[Stacks Project, Semistable Reduction, Lemma 11.10](https://stacks.math.columbia.edu/tag/0CEE).
