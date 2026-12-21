# Counting inversion coordinates

`RationalWeyl.inversionDimension` is the dimension of the tangent submodule of the intersection of the target unipotent radical and the opposite unipotent radical of the transported source. This is an intrinsic count for scalar measures in the product argument of AGIKMS v3, §§2.1–2.3.

`IntegralChart.counted_model` chooses homogeneous polynomial generators of the integral unipotent subgroup. The translation formula in the generators and the description of integral points give a triangular chart with the integral box. The infinitesimal parts of **the same generators** give a linear equivalence from the coordinate space to the image of the differential. For the represented unipotent subgroup this image is the tangent submodule, so its dimension equals the number of coordinates.

`counted_closed` transfers the coordinates through a closed immersion, keeping track of the injective differential. The tangent submodule maps to that of the image of the inverse image, which is the intersection with the representing subgroup. `counted_intersection` uses the smooth integral parabolic for the second cocharacter and the equality of the two intersections on all test schemes. This equality identifies their tangent spaces as well as their rational points.

Finally `CompactModel.IntegralLift.counted_inversion` applies the result to the target and the opposite of the transported source. `countedEntries` takes a finite root set whose scalar counts sum to `inversionDimension`. The construction proves existence with this count. It makes no assertion of dimension invariance for arbitrary topological coordinate systems.
