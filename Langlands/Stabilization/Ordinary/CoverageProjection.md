# Outside levels and an extension of central projection

This is the first step in proving `RealizedLevels.CoverageStatement`. The two constructions here deal separately with the outside compact subgroup and with the coupling of the local variables through height.

## A uniform threshold

`OutsideFits.restrict_iff` compares two compatible levels whose sets of places are nested. On the smaller away group, membership in the two compact subgroups agrees. Indeed, at a place added to the set, the new away group has coordinate one, which lies in the prescribed local level.

In `eventually_fits`, choose an ambient Hecke lift of the norm-one test and fix the given compatible level. Lift its open compact subgroup to a neighbourhood of one in the ambient group. By `Spectral.eventually_awayPart_mem`, the away parts of the compact support of the lift belong to this neighbourhood for all sufficiently large sets of places. Conversely, `Spectral.eventually_away_mem` applied to the compact subgroup of the original level puts its intersection with the new away group inside the inverse image of the finite right stabilizer of the lift. Taking the union of a common threshold with the original set gives both clauses of `Spectral.FitsLevel`. For the second clause `Spectral.ofFinite_away` uses the assumption that all infinite places are included.

## Extending the projection

Write $H$ for the adelic component, $Z_0$ for the given central subgroup and $U=Z_0\cap H^1$. The purpose of `Coverage.Correction` is to permit independent variation of a finite coordinate even when the resulting point leaves the height domain. It supplies a continuous homomorphism $d:H\to Z_0$ trivial on $H^1$, with trivial finite part, such that $d(x)^{-1}x\in H^1$ on the domain.

`correction_of_image` uses `CentralFibre.mem_domain_map`. The image of the map on real character duals gives exactly the allowed heights. Take a linear right inverse on the image and extend it linearly to the full ambient dual. Finite dimensionality follows from the rational character lattice by `Geometric.finiteDimensional_height`. Thus the extension is continuous. Compose with the ambient character logarithm, the positive torus `logSection` for the source of the central map, and the adelic map into $H$. The logarithm identity for the section gives the required correction on the image. `RepresentationGrowth.finite_positivePointMap` gives the finite coordinate assertion.

For an ambient lift $g$, `Correction.full` is the function

$$
 P_g(x)=\zeta(d(x))^{-1}\int_U g(u d(x)^{-1}x)\zeta(u)\,du.
$$

`Correction.full_eq` is `CentralFibre.project_eq` with shift $d(x)^{-1}$. Values off the domain can depend on the choices. For $z\in Z_0$, $d(z)^{-1}z$ belongs to $U$, so right invariance of the measure gives $P_g(zx)=\zeta(z)^{-1}P_g(x)$ everywhere. If $P_g(x)$ is nonzero then some central translate of $x$ meets the support of $g$.

## Compact translates

`full_translate` commutes the construction with left and right translations by elements of $H^1$. Compact subgroups lie in $H^1$, giving the finite right invariance in `full_right`. For the archimedean compact, `finite_rows` uses the common finite-dimensional space $W$ of left and right coefficients of $g$. At each point, the two-variable function on the compact defines a linear map $W^*\to W$ by evaluating a functional on its columns. The image lies in $W$ because point evaluations span $W^*$ by `RealReductive.span_range_eval_eq_top`. The simultaneous translates therefore belong to the image of the dual of the finite-dimensional space of these maps.

The integral construction is linear on compactly supported continuous functions. Its integrands there are integrable by closedness of the kernel and compact support. `linear_extension` extends this linear operator algebraically to all functions via a left inverse to the inclusion. Applying it to the space of simultaneous translates gives `full_finite`, since each individual translate still has compact support and is continuous.
