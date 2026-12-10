# Smoothness through normed product coordinates

Let a linear coordinate map from a real vector space induce its topology from a product of normed spaces. Let \(L\) be a continuous linear map from that space to a Banach space. On an open subset of a normed parameter space, a family that is smooth in each coordinate remains smooth after applying \(L\).

The seminorm bound for the induced topology bounds \(\|Lx\|\) by a constant times the supremum norm of finitely many coordinates of \(x\). The bound factors \(L\) through the range of the projection to those coordinates and extends it continuously to the closure by completeness of the target. Coordinatewise smoothness gives smoothness into the finite ambient product. To apply the closed-submodule theorem with a common universe, the proof takes the product of the parameter space and the finite ambient product, and restricts back along the inclusion into the first factor. This gives smoothness into the closed range. Composing with the extended linear map gives the result.

The argument combines the finite seminorm bound used in `ProductCoordinateScalarization`, `LinearMap.extendOfNorm`, and the calculus for closed submodules in `ClosedSubmoduleSmoothness`.
