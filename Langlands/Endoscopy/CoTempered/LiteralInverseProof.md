# Inverse lifts, left translations and the radical measure

This application of the compact diagram and reflection interfaces uses
the literal inverse representative for the return operator in AGIKMS
Theorem 6.5.1, Step 4. In `MainDiagram.LiteralInverse`, `back` is reducible,
so its Weyl quotient shares the measurable structure of `reverseDomain`.
The products `forthBack` and `backForth` have discrepancy one and end in
`unitLift`. In `same_preserves`, pushing the pullback measure forward
again gives the original measure by the homeomorphism inverse law.

For the two blocks $B,C$ of `ReflectionAdjoint.AdjointScalars`, write
$a(s)=B.\mathrm{left}(I,s)$ and
$b(s)=\zeta C.\mathrm{left}(I',-s)$. The equality of conductor slopes
in `OppositeGrade` cancels the two exponentials at $s,-s$ for the mixed
grade and at $2s,-2s$ for the pure grade. Hence $a(s)b(s)=1$ follows
from the product condition at zero. No norm condition is needed for this
part. Applying `LiftProduct.leftCocycle_of_scalar` twice gives both left
cocycles with direct scalar one, pointwise for every inducing representation.
`correction_product` computes the images of the units defining
`reverseCorrection` in the complex numbers. Unit cancellation gives exactly
the required product condition at zero. `literalScalars` takes these same
blocks, inversion fields and correction as witnesses, and uses double
inversion for both multipliers. This uses the scalar definitions of §A.6.

For `R : Reflection O`, `geometry` uses `radicalMeasure` and
`radicalCoordinates` to supply the radical and both quotient measures of
`ReflectionAdjoint.Geometry`. Each quotient receives the image of the
same chart measure under the map taking a radical element to its class.
The Iwasawa, closedness, half-modulus and Levi measure conditions remain
explicit inputs. The chart may use the self-dual additive measure.
`same_both` pulls the two measures back by their respective conjugation
homeomorphisms to get both measure-preservation hypotheses of the
same-Levi comparison. It does not identify an independently prescribed
opposite measure or prove the point presentation for a reductive group.
