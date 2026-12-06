# Reduction of the natural vanishing-cycles comparison at the Fourier origin

Laumon (1987), §2.3.2 and Proposition (2.3.2.1)(iii), pp. 159–160,
identifies the vanishing cycles of the Fourier transform with the stalk of
vanishing cycles of the compactified kernel at source infinity.
`FourierOriginFiniteChartComparisonStatement` gives the natural
Galois-equivariant form at the origin for the arithmetic generic
specialization cone. Given a functor of perverse inputs and a natural
identification of degree-zero lisse complexes with the shifted generic cones
of their transforms, it compares the monodromy of those lisse sheaves to the
degree $-1$ stalk at infinity. The comparison uses one finite-chart system
for all input functors.

`fourierOriginVanishingCyclesReduction` proves
`FourierOriginVanishingCyclesReduction`. In addition to the comparison
above, it assumes `CurvePerverseOriginGenericConeStatement`, the
concentration in degree $-1$ of the arithmetic generic specialization
cone of a perverse complex. For a nontrivial character, the arithmetic
Fourier transform preserves perversity of the Weil realization. Applying
`exists_originSpecializationLisseLift` to the composite with that transform
gives the lisse functor, the natural arrow to its extension by zero, and
the distinguished specialization triangles. The natural identification
of its degree-zero complexes with the shifted generic cones is the input
to the finite-chart comparison, which supplies the equivariant and
natural stalk identifications required by
`FourierOriginVanishingCyclesStatement`.
