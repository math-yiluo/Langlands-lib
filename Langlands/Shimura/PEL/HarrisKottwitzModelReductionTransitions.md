# Scalar reduction transitions on smooth Harris coefficient models

A `CMHarrisCoefficientModel` identifies the inverse image of the model
coefficients on the generic fibre with the supplied generic system. Suppose
the generic transitions have the scalar cokernel property
`IsPowerCokernelSystem`. Transport along this isomorphism recovers the
property for the inverse images of the model transitions.

For a smooth trait model, inverse image to the generic fibre is bijective
on morphisms into finite locally constant coefficient sheaves. Since the
model coefficient stages are finite locally constant, the reflection
theorem `isScalarCokernel_of_inverseImage` gives the scalar cokernel
property on the model. Inverse image preserves these cokernels and is
linear on coefficient homomorphisms, so the property also holds after
pullback to the special fibre.

`CMHarrisCoefficientModel.scalarCokernelIso` gives the resulting
identification of a coarse model stage with the cokernel on a fine stage.
Under that identification, the quotient projection is the original
transition of the model system.
