# Dominant coefficients of a Cartan Satake transform

`CartanDatum.dominantCoefficients` is the linear map obtained by restricting the
unnormalized Satake coefficients to the dominant subtype of a `CartanDatum`.
`CartanDatum.dominantCoefficients_surjective` proves that every finitely supported
family on that subtype occurs over a field of characteristic zero.

The proof uses the triangularity and finite lower sets in `CartanDatum`. For
each dominant element, the transform of its double coset characteristic
function has a nonzero diagonal coefficient and all other dominant coefficients
lie strictly below it. Induction on the cardinality of the dominant lower set
puts the point masses at those lower elements in the range. Subtracting their
finite linear combination and dividing by the diagonal coefficient puts the
remaining point mass in the range. The point masses span the finitely supported
families.

This is the triangular spanning argument for Satake coefficients in Pierre
Cartier, *Representations of \(p\)-adic groups: a survey*, Corvallis Part I
(1979), §4.2, applied to the unnormalized coefficients before restricting to
dominant indices.
