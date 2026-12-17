# Smooth regular pullback in the lifted charts

`KPArchRegularSmoothStatement` uses the pure archimedean subgroup of a rank-two trace cover with twist zero. Project to the infinite adelic group, then pass to the general linear group over the mixed real and complex space via `archimedeanGLCoordinates`. The statement asserts that this composite is a local homeomorphism, that the lifted charts give a real Lie group, and that `kpArchCorrectedPower` in these coordinates is smooth at each point whose power is regular semisimple at every infinite place.

For a smooth compactly supported complex function $b$ in these lifted charts, suppose that every point of its closed support projects to a regular semisimple element in every coordinate. Then `kpArchRegularPullback` is the function of a `SmoothCompactKernel` on the ordinary infinite adelic group. No invariance under a maximal compact subgroup is imposed.

This is a smooth version of the construction of `KPArchRegularLiftStatement`. Its geometric origin is the smoothness criterion for lifts through a local homeomorphism in `LocalHomeomorphManifold`. The trace sign is locally constant where the power is regular, and both Weyl factors are smooth and nonzero there. Compactness of the ordinary support follows from regularity of the projected closed support.
