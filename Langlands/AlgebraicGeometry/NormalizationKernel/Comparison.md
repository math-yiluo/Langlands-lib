# The comparison on affine parameter schemes

`Geometry.patch` places the geometric data for a finite normalization
into the affine conductor calculation. The complement of the chart is
in the open where the normalization is an isomorphism. Finiteness is
preserved by base change, and the chart comes with injectivity on
functions and the residue comparison.

For the slice group, `Geometry.Relates` associates a point to a framed
line if the point gives the coset of a unit displaying the quotient
section matched by the line. Every line has such a section and every
section is displayed by a unit. In the other direction a coset has a
unit representative, which gives a section and hence a framed line.
By `Patch.eq_iff` and `coset_eq`, equality of the two points amounts
to equality of the sections, equivalently isomorphism of the lines.
`pull_displays` and naturality of the geometric reduction identify
pullback with precomposition. `Displays.add` and the tensor formula
for matching sections give the multiplication law. These facts supply
`AffineComparison` for the construction of the universal family.
