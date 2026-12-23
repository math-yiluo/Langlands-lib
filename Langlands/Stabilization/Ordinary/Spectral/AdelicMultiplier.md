# The scalar law on projected adelic tuples

In Arthur, *A stable trace formula III*, §4, pp. 49–51, the transformed
terms are evaluated one infinitesimal character at a time. This module
proves the scalar calculation and the selection limit for the ordinary
discrete distribution on the full space `AdelicDiscrete.Tests`.

## Realizations

`Realizes t β x y` asks for archimedean operators satisfying `ScalarLaw`
on the discrete support at radius $t$. In each component there must be an
ambient test which restricts and projects to $x$, and whose image under
the operator restricts and projects to $y$. `realizes_action` constructs
such an image for every input from linear sections. `realizes_transform`
uses instead the ambient lifts in a finite-level transform.

Cofinal trace estimates yield trace class on the section of any tuple.
By central projection, replacing this section by a lift with the same
projection preserves the integrated operator. The integrated scalar law
on the ambient lift followed by restriction therefore gives
`Realizes.character_eq`. For any map to common labels on which the
scalar depends, `Realizes.slice_eq` pulls that scalar out of the sum
on each fibre. The label maps can identify different characters.

## Limit

`limit_of_slices` takes a summable expansion and the equalities of sums
for positive powers of a selected multiplier. The absolute values of the
original coefficients dominate the multiplied coefficients, by the strip
bound on nonzero terms. The peaking property and dominated convergence
for sums leave only the selected coefficient. `ordinary_limit` applies
this to the adelic discrete distribution via `hasSum_ordinarySlice`.
The realizations may vary with the power. The results assume the input
strip bound and scalar laws and do not construct the archimedean
multiplier theorem for arbitrary groups.
