# Integrability on a fixed interval plane

`DatumGramContour.weightedPlaneKernel` multiplies an unweighted coefficient $g(v)$ by the Laplace weight of an original Weyl index evaluated at the plane parameter. `integrable_weightedPlaneKernel` assumes the chart matches the ranks, the profile is smooth with compact support and $g$ is almost everywhere strongly measurable with a uniform polynomial bound in the imaginary centre norm.

In a nonzero centre space choose a unit direction and use orthogonal line coordinates. Pulling $g$ back along the imaginary coordinate map gives the required polynomial bound on the strip with real part fixed at zero. `stripDecay_laplaceWeight_mul` gives decay of order greater than the dimension. By `lineParameter_eq_planeParameter` this controls the desired plane at the original real base. The Laplace factor is continuous by `continuous_planeParameter` and `differentiable_laplaceWeight`, so `integrable_one_add_norm` supplies an integrable majorant. A zero-dimensional centre space is a singleton of finite measure.

`weightedPlane_zero_mem` applies `HeightIntervalChart.planeEntry_zero_mem` at zero real base. The condition on the one-interval chart remains explicit.
