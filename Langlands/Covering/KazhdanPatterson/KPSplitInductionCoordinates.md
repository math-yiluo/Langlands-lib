# Split archimedean induction coordinates

`KPSplitInductionCoordinates` records a factorization of the measure-preserving induction coordinates for the infinite adelic general linear group. It requires

\[
j(y,z,t)=a(t)b(z)k(y),\qquad a(0)=1,
\]

with `k` continuous, `(z,t) ↦ a(t)b(z)` proper, `a` smooth in the mixed real matrix coordinates and the weight `r(t)` smooth. This form is motivated by separating the variables dual to imaginary induction parameters. It allows a weight such as an exponential of a linear combination of those real variables. Existence of the factorization is a hypothesis.

`proper_b` restricts the proper map to the closed slice at zero. `kpInductionFibreCoordinates` records the mixed matrix of `b(z)` together with its inverse. This map is proper by the closed embedding of units into the product of the algebra with its opposite, followed by the homeomorphism removing the opposite. These maps give `chart`, an instance of `ProperInductionChart`.

For compact `X` and a fibre measure finite on compact sets, `nonempty_slice` constructs a smooth induction slice for every compactly supported smooth test `f`. The extra coordinates at `(x,y)` are the matrices of `k(x)⁻¹` and `k(y)`. A linear homeomorphism encodes the four matrices in a finite-dimensional inner product space. Matrix multiplication then forms the argument `k(x)⁻¹ a(t)b(z) k(y)` in ambient coordinates. On the open inverse image of the units the expression from `coordinateExtension` of `f` multiplied by `r(t)` is smooth. All actual arguments belong to this open set. The compact cutoff in `ProperInductionChart.nonempty_slice` gives the result.

`IsKPRapidAtLevel.of_split` takes a Euclidean encoding in the appropriate real dimension and applies `IsKPRapidAtLevel.of_fourier`. This gives rapid Hilbert–Schmidt decay at fixed level under the split coordinate hypotheses, with Haar measure on the group, a probability measure on the compact space and an s-finite fibre measure finite on compact sets. The representation hypotheses include archimedean unitarity, commutation with the level, bounded recovery on fixed vectors, continuous covariant orbits on total sets and individual smoothing for the measurable family of fibre isometries tested in the matrix and inverse coordinates.
