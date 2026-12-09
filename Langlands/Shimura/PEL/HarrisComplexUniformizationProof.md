# Complex uniformization of the Harris CM tower

`cmHarrisComplexUniformization` proves
`CMHarrisComplexUniformizationStatement` by applying
`cmHarrisComplexUniformization_of_inputs`. It uses the exponential
system supplied by `complexExponentialStatement`, along with
`harrisRealHodgeComparison` and `harrisFormArithmetic`.
The theorem `complexRiemann` supplies algebraization and full
faithfulness for periods. The theorem `complexPolarizationRiemann`
identifies polarizations with positive integral Riemann forms and gives
the prescribed values of the finite Weil pairing.

The construction uses an embedding of the algebraic closure extending
the distinguished CM embedding. Its common finite nonempty index is
the set of positive rational classes of locally standard Harris forms,
with the discrete topology. The period comparison yields continuous
bijections from the geometric level's complex points to the product
of this index and the corresponding double quotient. Compactness of
the source and the Hausdorff property of the target make these
homeomorphisms. Their compatibility with every transporter follows
from the compatibility of the period comparison with the level maps.

This is the complex uniformization of Harris and Taylor, *The Geometry
and Cohomology of Some Simple Shimura Varieties* (2001), §III.1,
printed pp. 91–92. Kottwitz, *Points on Some Shimura Varieties Over
Finite Fields*, J. AMS 5 (1992), §§7–8, gives the arithmetic
classification underlying the form index.
