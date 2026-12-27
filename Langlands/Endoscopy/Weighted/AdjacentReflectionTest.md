# Exceptional reflection tests on a signed complex

For the normalization comparison of Mœglin–Waldspurger I.6.3 (13), this module derives two exceptional reflection tests using the adjusted positive side. They apply to a cycle satisfying `Adjacent.Supported`. The hypotheses on the opposite side are stated as annihilation conditions for periods of the cup pairing.

`SliceAction` gives the action of the reflection on the original tori and scalar group, its unique inversion and fixed direction, and conditions on the two-root kernels. `cochain` and `point` show that on the slices in the enlarged complex the reflection only permutes auxiliary coordinates. The corrections to the action disappear because the distinguished auxiliary coordinate is one in degree zero and the distinguished root is one on the point kernel. The centralizer preserves the point slice since its elements fix the distinguished index. The differential takes the cochain slice into the point slice.

* With positive geometric side, `Supported.period` uses square roots in the two tori and the scalar group to obtain a norm kernel. Given a logarithm of the opposite reflection value whose reflection norm is a period, annihilation of the point slice by that period gives `DescentTest.of_kernel`.
* With positive dual side, `Supported.cube` uses a surjective coordinatewise exponential compatible with the adjacent pairs. It assumes regularity of the cubed cochain and annihilation of all point periods in the logarithmic slice by the geometric reflection value. `logs` takes the inverse image of the point slice under the differential as cochain subgroup. Equivariance gives centralizer stability. `Map.fixed_cube` lifts the required cubes into the respective fixed logarithmic slices, hence into this subcomplex, as required for `DescentTest.of_fixed`.

Both tests refer to the adjusted cycles. Transport to the original coordinates and the choice of boundaries are separate steps.
