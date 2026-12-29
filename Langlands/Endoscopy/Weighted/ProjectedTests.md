# Projected weights as linear forms on tests

The starting point is the ordinary twisted integral in Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.2, pp. 185–187. The terms in the limiting sum use the same test,
translated point and centralizer quotient, with the weight projected
to the intermediate Levi. The construction below supplies this part
of the comparison of shifted formulas in `ShiftedIntegrals`.

## Integration

For a `UnitDeformation`, an intermediate Levi and a shift, `testIntegrand`
maps a complex function on the twisted space to a function on the left
quotient by the chosen subgroup of the centralizer. On a representative
\(g\), it multiplies the test at the twisted conjugate by the character
at \(g\) and the twisted weight of the projected heights. The proof of
linearity works on quotient representatives.

`integrableTests` is the subspace where this function is integrable
against the given quotient measure. `integrateTests` integrates there
and multiplies by the twisted discriminant factor. `projectedTest`
uses an algebraic linear extension to all functions, as required by
the domain of the ordinary forms. `projectedTest_eq` gives the
integral formula on the entire integrable subspace. No formula or
continuity is asserted for the extension on other functions.

## Unit specialization

`HasCharts.integrable` applies `movingUnitTerm` to the two charts of
the deformation. It gives integrability of the unit test for every
intermediate Levi simultaneously near the identity in general position.
`HasCharts.projectedTest_eq` therefore identifies the linear map on
the unit test with `UnitDeformation.value` on that same set.

On a `HeightOrbit`, `intervalTest` indexes these linear forms by the
original Levi interval. The embedding uses the identity isometry, so
the subspace at each index is exactly the flat of that Levi.
`ordinary_test` uses the projected height family and its invariance to
obtain `OrdinaryAt`. Given the ordinary integral formula for another
family on that orbit, `common_test` now supplies `RootList.CommonOrbit`.
The input includes the charts, the intersection formula for the
flats of joins, and the prescribed quotient measure. The result is
for the integral before division by a component index, in the
convention of `twistedUnitIntegral`.
