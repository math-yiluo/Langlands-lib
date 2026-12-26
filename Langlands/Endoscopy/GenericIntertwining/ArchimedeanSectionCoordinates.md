# Four exponential coordinates for the opposite cell

`ParabolicPair.exists_local_opposite_coordinates` constructs smooth local factors for elements near the identity. A map on the ambient real algebra, smooth at one and zero there, returns four Lie algebra vectors whose exponentials multiply in the order $\bar N M A N$ to give the original group element. This auxiliary result supplies the local smoothness needed for induced sections.

The sum map from the four spaces contains the Lie algebra in its range. This follows from `oppositeNilradical_sup_parabolicSubalgebra`, `parabolicSubalgebra_eq` and the splitting of a Levi vector into its split coordinate and the difference in `sub_splitCoord_mem_zeroLevi`. A linear section on the range restricts to a continuous linear splitting on the Lie algebra by finite dimensionality.

Take the ordered product of exponentials of the components of that splitting. Its derivative at zero in the ambient algebra is the inclusion, by the product rule and the identity differential of the exponential. Composing with the local logarithm and the projection to the Lie algebra gives the group chart at one, with identity derivative for the resulting map of the Lie algebra. The inverse function theorem gives a smooth local inverse. Composing it with the projected logarithm and using chart injectivity near one gives the desired local factorization.
