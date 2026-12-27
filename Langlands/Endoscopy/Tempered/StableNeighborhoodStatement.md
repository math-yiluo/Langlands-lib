# Stable orbital rows near the origin

`Langlands.Endoscopy.Tempered.StableNeighborhoodStatement` is a derived local comparison for the stable factors of the orbital sums used with the character expansion in AGIKMS, Appendix D.4, pp. 188–189.

Let $G$ be a connected reductive affine group locally of finite type over a nonarchimedean local field $F$ of characteristic zero. Let $e$ be an open partial homeomorphism from the rational Lie algebra to $G(F)$ defined at zero and satisfying `IsLieExponential` throughout its source. There is a neighborhood of zero contained in this source with the following property for each $X$ in the neighborhood.

* Take a convergent Lie kernel with compactly normalized torus measures and a family of regular Lie rows. In the selected row the points represent the rational orbits in the stable class of $X$, computed using any separable closure of $F$, and all the row weights are one before including the Lie discriminant factor.
* Take an identity-twist group row representing precisely the rational conjugacy classes in the geometric class of $e(X)$, without repetition. Its centralizer measures give the largest compact open subgroups volume one, and its factors are the normalized group discriminant factors at its own representatives.

Then `ChartRows.Fiber` holds for these rows in $e$. In particular each rational orbit on either side meets the chart, and within the chart the classes and the weights, including the discriminant factors, correspond. The neighborhood is chosen before the coefficient closure, kernels, rows and representatives. The group quotient measure is still the one in the group datum. `Fiber` itself makes no assertion of its compatibility with an ambient Haar measure.
