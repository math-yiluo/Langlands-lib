# Joint face expansions for centre-finite, compact-bifinite functions

`chamberFaceBasepoint` sets the central coordinates to zero and the active coordinates to minus the face depth minus one, retaining the given complementary coordinates.

For a smooth centre-finite, `K`-bifinite function, the theorem
`ParabolicPair.exists_coefficientFaceLogarithmicExpansion` supplies an
absolutely convergent polynomial series in the joint central and active
coordinates at any fixed nonpositive complementary point. The degree bound
is that of the chamber expansion. The support is contained in the chamber
frequency image, and at strictly negative complementary coordinates the
coefficients satisfy the exact joint fiber formula.

The chamber and face holomorphic jets agree on their complex overlap by
their common restriction to real points. On any smaller active product of
half-planes, the period expansion of the continuation gives active
polynomials with holomorphic parameter evaluations. The compact-translate
functional recovers the scalar function from the order-zero jets.
`exists_chamberFaceJointPolynomialSeries` then gives the joint series at the
chosen complementary point. Every nonpositive complementary point can be
used as the complementary coordinates of the center of the face tube.

This produces the normalized series in signed simple-root coordinates for
the standard-face expansion of Casselman and Miličić, *Asymptotic behavior
of matrix coefficients of admissible representations*, Duke Mathematical
Journal 49 (1982), §6.

`exists_coefficientFaceLogarithmicExpansionWithBounds` gives one open
neighborhood of the complementary parameter and one set of active
thresholds. For each fixed deep argument, the norms of the joint terms
are bounded by a summable family uniformly on any compact set of
nonpositive parameters in this neighborhood. This follows by retaining
the compact bounds from the Taylor expansion through the active
polynomial expansion and the joint reconstruction. Evaluating at the
original complementary parameter recovers the single point assertion.
