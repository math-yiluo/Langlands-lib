# Sections at imaginary parameters and ordinary normalized induction

`TemperedInduction.embedding` sends a vector to the section reconstructed by
`R ν`, followed pointwise by the given linear equivalence `j`. Right
translation in `Induces` gives equivariance and converts the
open stabilizer of the vector into one open stabilizer of the whole function.
Reconstruction is injective since it is a linear equivalence.

For covariance, project a point of the parabolic onto the literal Levi
image and write it as the product of that projection and a radical element.
`leviPointsEquiv` identifies the projection with an element $m$ of the
inducing group. Unimodularity of the radical makes the parabolic half
character factor through this projection.

Ordinary conjugation on the radical is the composite of the inverse of the
chart action at the twisting origin with the chart action at $m$. The Haar
character of each chart action is the square of its positive chart root,
by uniqueness of measure scaling. The two actions therefore give the
ordinary positive half character $r(m)/r(1)$. In comparing the characters,
`char_borel` identifies the inherited measurable structure with the Borel
structure used in the normalizer character. The lattice phase is one at zero.
At a general imaginary parameter, the
hypothesis on `j` incorporates the phase in the inducing Levi action. This
leaves the same positive half character in both covariances.
