# The integral Lie lattice and a simple pole over a ramified field

This module applies the order-two calculation of `ToralPoleDecomposition` to the order-one Levi discriminant in the base comparison of Halleck-Dubé, Lemma 16.20, pp. 158–159. The field is a `RamifiedRootStage` splitting the pinned torus and trivializing the given unramified quotient. All orders in the hypotheses of `RamifiedPoleTarget` use the base normalization.

## The two lattices

`towerPoint_ramified_integral_iff` tests integrality of group points in geometric coordinates using `RamifiedRootStage.integral_iff`. `towerImage_ramified_mem_iff` gives the corresponding Lie lattice criterion for smooth models. It expands in an integral basis to descend coefficients and uses generation of the extended lattice by base vectors for the reverse implication. These arguments adapt `RootCoordinateDescent` and `StageLieLattice` to the ramified field.

## The root coordinate

`ramified_order` shows that a discriminant of base order one has order two over the stage. It uses invariance under conjugation, base change of the discriminant and `ord_of_one`. The inverse upper root element translates the diagonal vector by the product of its parameter and the root value in the pinned root direction. When the root value has base valuation at least $1/2$, division by a stage uniformizer leaves an integral scalar. The geometric lattice criterion and primitivity of the root vector give `ramifiedUpper_displacement`. In contrast, the group element at a parameter of stage order $-1$ is outside the integral subgroup by the upper root integrality criterion.

`exists_ramifiedPoleLine` lifts a regular cocharacter through the torus model, checks its centralizer and uses the positive pairing to place the upper root in the radical. This supplies the direction and displacement hypotheses of the pole calculation, as in `RootStageDirection`.

## Support

`ramifiedPoleTarget_of_diagonal` derives integrality of the target from integral toral coordinates. `RamifiedPoleTarget.stage_support` applies the order-two theorem to identify exactly those inverse translates of the target in the Lie lattice. The translating element is a product of a pinned torus point, an upper root coordinate evaluated on a lifted residue parameter divided by the uniformizer, and an integral point. Applying this to the diagonalizer itself gives `decompose` for any integral source. The residue parameter may still be zero in this description.
