# Dominated convergence for distributions

`HasDominatedTestConvergence μ D` means that the values of the distribution on a sequence of real tests tend to zero if their absolute values are bounded by a constant times the absolute value of one fixed test and the sequence is eventually zero at almost every point. The index from which the tests vanish may depend on the point.

This condition isolates the use of integration in the quadratic level cutoff argument. A locally integrable complex function gives such a distribution by the dominated convergence theorem, with majorant given by the fixed test times the density in absolute value, scaled by the same constant.

Suppose a continuous linear map on tests is given on a set by composition with a map followed by a fixed scalar weight, and vanishes elsewhere. If the inverse image of every null set within this set is null, precomposition of the distribution preserves the condition. Both the varying tests and the fixed test acquire the same scalar factor. Restriction follows by taking the identity map.

For the Jacobian-normalized chart transfer the map is the inverse chart on the target and the weight is the reciprocal absolute Jacobian evaluated at the inverse image. The forward chart takes null sets to null sets. To see this for two finite-dimensional spaces with independently chosen additive Haar measures, identify the spaces by a continuous linear equivalence, use the differentiable image theorem on one space and apply uniqueness up to scaling of additive Haar measure.
