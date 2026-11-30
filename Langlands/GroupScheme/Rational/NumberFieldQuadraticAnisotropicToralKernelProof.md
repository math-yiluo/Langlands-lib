# The anisotropic quadratic toral kernel over number fields

`numberFieldQuadraticAnisotropicToralKernel` proves
`NumberFieldQuadraticAnisotropicToralKernelStatement` in every universe. For a
maximal anisotropic torus `i : T ⟶ G` split by a quadratic Galois extension
`L/F`, the image in the simply connected group `G` of a cocycle of `T` is
trivial if the cocycle is trivial on the pullback cover at every real place.

The proof applies
`QuadraticAnisotropicToralKernel.numberFieldQuadraticAnisotropicToralKernel_of_rankOneSubgroup`
to `quadraticAnisotropicCorootRankOneSubgroup`. The reduction decomposes the
identity of the split torus into its simple coroot components and descends
the components to `F` by the quadratic involution on the two lattices. It
uses the closed subgroups of inner type `A_1` supplied by the rank-one
theorem and applies the inner type `A` Hasse kernel to the corresponding
cocycles. Induction through the inner twists by partial products then
gives the triviality of the full image.

The coroot basis is the one used by Platonov and Rapinchuk, *Algebraic
Groups and Number Theory* (1994), in the proof of Lemma 6.18, printed
p. 330. The inner-twist induction adapts the componentwise argument in
their proof of Proposition 6.25, printed pp. 394–395.
