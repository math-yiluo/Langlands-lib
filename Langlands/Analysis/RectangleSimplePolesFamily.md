# The rectangle formula with finitely many parameter-dependent poles

On almost every parameter slice, the denominator is a product of distinct
linear factors with poles strictly inside the rectangle. The numerator is
complex differentiable on the closed rectangle. The finite residue sum
on that slice uses the values of the numerator divided by the product of
the other factors at each pole.

`rectangleBoundaryIntegral_integral_div_prod_sub` takes corners `z` and
`w` with `z.re ≤ w.re` and `z.im ≤ w.im`, an s-finite parameter measure,
and joint Bochner integrability of the quotient on each of the four
edges (`HasIntegrableRectangleEdges`). It states that the oriented
boundary integral of the parameter integral equals `2πi` times the
parameter integral of the slice residue sums
`∑ p, simplePoleCoefficient (g x) (S x) p`. The proof applies the
four-edge Fubini identity `rectangleBoundaryIntegral_integral` and then,
on almost every slice, the single-slice formula
`rectangleBoundaryIntegral_div_prod_sub`. The set of poles may have
different cardinalities on different slices.

This is the family form of the finite residue calculation used in
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §III.6, p. 660.
