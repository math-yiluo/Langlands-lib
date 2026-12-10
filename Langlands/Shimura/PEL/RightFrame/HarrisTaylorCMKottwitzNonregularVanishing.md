# Vanishing on nonregular rational orbits

`NonregularGeometricVanishingStatement` concerns a finite test supported on
points whose matrix coordinate at a fixed place over a rational prime has
separable characteristic polynomial. If a rational similitude has
nonseparable reduced characteristic polynomial, its orbital integral against
the product of this finite test and a real test is zero. The statement
allows any measurable structure on the orbital quotient and any measure
for that structure.

The proof `nonregularGeometricVanishing` computes the characteristic
polynomial of a rational point's local coordinate. The place tensor
decomposition sends \(1\otimes a\) to \(1\otimes a\) at the chosen place.
The reduced characteristic polynomial in the matrix chart, reindexed to
the reduced degree, is the coefficient extension of the rational
polynomial. Separability is equivalent before and after the field map.
Local conjugation preserves the characteristic polynomial because the
matrix coordinate of the conjugator is a unit.

Finite localization sends a conjugate of the finite adelic diagonal to a
local conjugate of the rational point. A nonzero value of the finite test
there would therefore force rational regularity. The function on the
orbital quotient vanishes pointwise, which gives the zero integral.

`GeometricSide.value_eq_sum_regular` applies the vanishing to the Borel
quotient measures in `GeometricSide`. Each summand with a nonregular
rational representative is zero, so the sum restricts to the regular
representatives.

`hasRegularFiniteSupportAt_split` applies the support criterion to product
tests from the decomposition `localSplit`. At the auxiliary prime,
evaluation of the full finite adelic point agrees with evaluation of its
away component. A nonzero product has nonzero away factor, so its
auxiliary matrix coordinate is regular.
