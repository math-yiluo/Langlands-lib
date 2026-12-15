# Central averages of the spherical units

`kpTraceCentralLevelUnit U f` means that `f` is one on `U` and that each point
where it is nonzero has a central translate in `U`. This isolates the
level and support conditions in `IsSphericalCosetFunction` at the identity.
The condition pulls back along group isomorphisms identifying the levels.
With inverse central equivariance it gives the spherical unit formula by
commuting the central factor past the first level element. Conversely,
the support condition gives a double coset expression using the identity
as first level element. `kpTraceCentralLevelUnit.spherical_average` applies this
argument to the pullback of a central average using `centerAverage_mul`.

For positive rank the average of `kpTraceLinearTailUnit` normalized to
one at the identity satisfies the level condition for the integral subgroup.
At a tame place the corresponding assertion for `kpTraceTailUnit` holds
on the lifted level. Indeed, the determinant of a level element is a unit,
so the two average formulas in `KPTraceTensorUnit` apply there. The
linear function already has integral support. For the covering function,
removing the coefficient of an element over an integral matrix by central
translation places it in the lifted level. Central averaging preserves
support on central translates since the integrand is zero elsewhere.
