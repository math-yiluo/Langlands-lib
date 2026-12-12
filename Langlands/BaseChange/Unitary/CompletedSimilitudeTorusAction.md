# Base change and cyclic action of the completed torus

`CompletedQuadraticCoefficientChart.evalTorus_baseChange` shows that base change repeats the base diagonal coordinates and multiplier at each upper coordinate. Its proof uses the tensor evaluation on the base coefficient algebra and the common restriction of the scalar coordinates to the base field.

`CompletedQuadraticCoefficientChart.torusShift` is the arithmetic shift. The theorem `evalTorus_action` shows that the datum's cyclic generator acts by the corresponding power of this shift. In the proof each quadratic diagonal unit is written as \(a+bt\), where \(t\) is the extended trace-zero unit. Away from the wrap the next coordinate evaluates \(a\), \(b\), and the multiplier. At the wrap Frobenius applies to these scalar values and sends the trace-zero evaluation to its negative exactly when it exchanges the two quadratic evaluations. Iterating this calculation and using the power relation for the prescribed generator gives the equivariance.

This coordinate calculation provides the extension and action identities for the diagonal Levi presentation in the elementary-function method of Labesse, “Fonctions élémentaires et lemme fondamental pour le changement de base stable,” Duke Mathematical Journal 61 (1990), pp. 519–530, pp. 520–522.
