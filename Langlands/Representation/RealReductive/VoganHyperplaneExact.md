# Exactness of coinduction across a Lie hyperplane

For a `Hyperplane` with finite-dimensional ambient Lie algebra, `coinducedComplex` applies sequence coinduction term by term with the differential acting on each coordinate. The counits make it a right adjoint complex. When the common group is compact and topological, `Hyperplane.exact` proves exactness at every positive degree where the original complex is exact.

For a differential $p:V\to W$ choose a group intertwiner $s:W\to V$ with $p s p=p$. Indeed the group modules are semisimple by `KFiniteDual.isSemisimpleModule`, so a section over the range extends to the whole target. Each entry of a cycle lies in the range of $p$, and applying $s$ coordinatewise gives a preimage that still has finite orbit span. Only group equivariance is needed for this step.

For a further geometric map $r$ of pairs, `derived_iff` identifies the derived right adjoint of restriction along $r\circ i$ with the derived right adjoint along $r$ evaluated on sequence coinduction along $i$. Apply `coinductionZeroCohomology` and `coinductionDegreeZero` to an injective resolution, its sequence complex, and a termwise right adjoint for $r$. Uniqueness of the derived value transfers the result to the specified representative. This is an internal application of the degree-zero composition argument to the hyperplane model.
