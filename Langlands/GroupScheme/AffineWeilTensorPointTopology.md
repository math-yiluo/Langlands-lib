# Evaluation topology on tensor-valued Weil restriction points

The representing equivalence sends a point of the affine Weil restriction over a test algebra to a point of the original group over the tensor product. For any regular function on the original group, its pullback by this map is evaluation of the universal point followed by tensoring the test point. An induction on that tensor proves continuity from addition and the continuous maps that insert a fixed element in the first factor.

For locally compact Hausdorff coefficient rings, the affine finite-type point spaces are locally compact Hausdorff. The test ring is second countable, so its affine point space is sigma compact. The open mapping theorem for topological groups makes the continuous multiplicative bijection a homeomorphism.

The proof uses the coordinate formula of `AffineWeil.pointsEquiv_coordinates` and the evaluation topologies on both point spaces, as in the local general linear comparison in `GeneralLinearBaseChangeLocal`.
