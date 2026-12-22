# The global K-group of the quarter-turn centralizer

`modelGlobal` constructs a one-component global K-group over $\mathbb Q$
with the centralizer of the quarter turn as its group. The component and
local product conditions are those of Arthur, *A stable trace formula I*,
§4, pp. 51–53. The levels are induced from the split ambient levels with
the identity conjugator, as in the descent of *A stable trace formula II*,
§§1–2, in particular (2.8).

The hypotheses are `CentralizerStatement`, `Hilbert90Statement` and
`RestrictedProductStatement` for the ambient product of two copies of
$SL_2$. At a place $v$, `modelLocalMap` applies the localized model
inclusion. For finite $v$, `modelLevel` takes the inverse image of the
ambient split compact open subgroup. The localized inclusion represents
the full point centralizer. Thus it defines a closed embedding on points,
which gives compact openness of the inverse image. The restricted product
criterion for these subgroups follows from `SingleComponent.centralizer_restricted`
and the ambient criterion. `SingleComponent.global` then applies with the
triviality of cocycle images from `ModelComponent`. The isomorphism
`modelGlobalIso` to the unique component is the identity on the model.

For every finite place `descendantComparison` sends the coefficient points
of the canonical descendant to the points of the chosen local component.
It first uses `ConnectedCentralizer.descendantIso` and then the comparison
between coefficients and rational points after base change.
`modelLocalMap_coeff` identifies the image of the resulting point in the
ambient group by naturality. Since the descendant isomorphism respects
the inclusions, `descendantComparison_mem` shows that membership in the
integral subgroup is equivalent to membership in `descendantLevels` for
the identity quotient, the split levels and the identity conjugator.
This comparison holds at every finite place, including the places where
hyperspeciality is not asserted.
