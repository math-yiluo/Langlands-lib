# The Bernstein quotient and the full alcove invariants

`bernsteinRealization` proves `BernsteinRealizationStatement` in
`FacetHeckeRealization`. All constructions take place over one local field.
The coefficient ring is the group algebra of the projected height flat.

The proof applies `bernsteinRealizationReduction` to three results.
`iwahoriBruhat` labels the double cosets of the pointwise alcove fixer.
`iwahoriHeckeCorner` realizes the complex Hecke algebra in the convolution
corner for that fixer. If a regular point is separated from the base
alcove by at least one wall, `alcoveStep` supplies a reflection that
reduces the number of separating walls by one.

With these inputs the reduction constructs an adapted minimal parabolic and
takes the Hecke orbit of the normalized vector supported on the product of
that parabolic and the alcove fixer. It identifies the kernel with the
Bernstein ideal and the image with all right alcove-invariant functions
satisfying the stated left covariance. It also gives unique finite Weyl
coordinates in the quotient, the coefficientwise convolution formula, the
image of the spherical sum and evaluation at the identity. See
`FacetBernsteinAssembly` for the construction and the induction conventions.
