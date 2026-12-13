# Projections of a translated flat family

Suppose the flat family of \(f'\) at \(\nu_0\) agrees with the right translate by \(h\) of that of \(f\). Write \(\Delta_h(x)\) for `iwasawaHeightIncrement` of the projections of \(h\) and \(x\). The factorization `borelIwasawaHeightCharacter_mul_right` and cancellation of the nonzero height character show that the section
\[
 x\longmapsto \exp\Big(\sum_j \Delta_h(x)_j(\nu_j-\nu_{0,j})\Big) f'(x)
\]
has flat value at \(\nu\) equal to the translated flat value of \(f\).

`exists_projectedFlatFamily` averages these sections over the full compact preimage against one finite weight. Its submodule hypothesis allows the averages of smooth profiles of the increments times \(f'\). The displayed profiles are smooth. Flat deformation commutes with the averages because the Iwasawa diagonal is unchanged on right compact cosets. At \(\nu_0\) the profile is one, so the specialized average deforms to the average of the flat family of \(f'\).

The full compact orbit of each average spans a finite-dimensional space by `finite_rightAverage`. The entire family of averages also has finite-dimensional span by `finite_rightAverage_mul`, using compact finiteness of \(f'\) and the upper triangular invariance of the increment in an Iwasawa decomposition. Each point evaluation is entire by `differentiableOn_integral_of_bounded`, since the integrand is jointly continuous and the averaging group is compact.
