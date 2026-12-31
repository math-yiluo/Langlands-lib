# Reduction of the full fixer to a descended grading

The theorem `geometricReduction` proves `GeometricReductionStatement` from
`FacetTameDescentModel`. Under the chart and tameness hypotheses of that
statement, let `Γ` be a standard geometric grading and let `L : M.Grading`
descend `Γ`. For any choice of coordinates `f`, the proof constructs a
reduction `f.Reduction M`. Its homomorphism from `C.fixer v` onto `M.H` has
open kernel and gives the prescribed action on leading terms.

## Reduction in the split group

`geometricPointReduction_of_origin` uses `originModelExistence` to choose
an integral model at the origin with the prescribed split reduction `Γ.S`.
The model comes from simultaneous lifts of the charts and the criterion for
integrality in terms of characters and the Lie lattice. Next, `shiftExistence`
supplies a torus point `h` realizing the shift by `v`.
By `originFixerIntegral`, conjugation by `C.point h` carries the full fixer
into the integral points. Reducing these conjugates gives the homomorphism
`fixerReduction` into the geometric points of `Γ.S.G`.

For each point `z` in the image, `originInertiaFixed` gives
`Γ.S.autPoints Γ.θ z = z` and `originFrobeniusFixed` gives
`Γ.twistPoints (arithmeticFrobenius k • z) = z`. These two equalities
put `z` in `Γ.FixedPoints`. Conversely, `originSurjective` lifts each
point of `Γ.FixedPoints` to the full fixer. It uses tame parameters to
find a Galois-fixed point in the fibre of the shifted reduction and
descends that point to the base field. Thus the image includes every
simultaneous fixed point, even when the fixed group is disconnected.

`originKernelOpen` gives openness of the
kernel in the ambient rational points, and `originEquivariant` identifies
the transformation of expanded leading terms with the adjoint action of
the reduced element.

## Factorization and descent

`geometricFixerReduction_of_point` factors the homomorphism through
`Γ.fixedPoint`, which identifies geometric points of `Γ.C` with the
`Γ.θ`-fixed points. Injectivity makes the factor `ρ` multiplicative and
preserves the kernel. The image equality becomes the equivalence between
membership in the range of `ρ` and `Γ.TwistFixed`. Composing `ρ` with
`Γ.fixedPoint` recovers the point used in the adjoint action.

Finally, `geometricReduction_of_fixer` applies
`Chart.Coordinates.nonempty_reduction_of_fixer`. The descent data identify
the image of the injective map `descentMap` on rational points of `L.C`
with exactly the same twisted fixed points. Inverting this map on its
range and then applying the inverse of `L.groupEquiv` gives a map onto
`M.H` with the same kernel as `ρ`. In each degree, injectivity of the
grading map and the Lie comparison in the descent data turn the adjoint
identity into the required equality in the common grade whenever both
leading terms belong to that grade.
