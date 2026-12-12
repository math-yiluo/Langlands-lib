# Chamber and face coefficients on a real logarithmic slice

The map `ParabolicPair.chamberFaceSplitMap` assembles central coordinates,
complementary simple-root coordinates and active simple-root coordinates into
a point of the minimal split component. The simple-root coordinates are the
negatives of the root values. Fixing the central and complementary parameters
gives an affine slice with linear direction `ParabolicPair.chamberFaceActiveDirection`.

The theorem `ParabolicPair.hasLogarithmicExponentShiftCover_chamberFace` projects
the finite leading-exponent cover of the chamber to the active logarithmic
weights. An active coordinate vector takes value \(-1\) on its simple root and
zero on every other simple root. Since each positive root is a nonnegative
integer sum of simple roots, subtracting a sum of positive roots increases
each active weight coordinate by a nonnegative integer.

The theorem `ParabolicPair.hasSum_facePolynomialFiber` compares the chamber
expansion with an absolutely convergent logarithmic polynomial expansion on
the same real slice. The complementary coordinates are strictly negative and
the active coordinates range over a product of negative half-lines. Restrict
the chamber terms to the slice and collect them by normalized active weight.
The multivariable uniqueness theorem identifies each resulting polynomial with
the corresponding polynomial of the other expansion. The exact fiber formula
then holds at all real active coordinates on the slice.

This comparison formalizes the coefficient identification on the chamber overlap
used in the passage to standard faces in Casselman and Miličić, *Asymptotic
behavior of matrix coefficients of admissible representations*, Duke
Mathematical Journal 49 (1982), §6.
