# Composition through an included induction

In the diagram of Mœglin and Waldspurger, *Le spectre résiduel de
GL(n)*, §I.8, p. 634, the quotient operator acts on the image of the
segment operators. To compose through that image in the category of
meromorphic presentations, one needs control of the image of the
numerator at every parameter and entireness of the composite chart
entries.

`MeromorphicFamily.range_le_of_dense` transports the inclusion and
the numerator to exponent zero. In the algebraic quotient by the
fixed image, each linear functional of the transported numerator is
entire by `MeromorphicFamily.differentiable_compactNumerator`. It
vanishes on the dense set, hence everywhere. The functionals separate
points of the quotient.

`compactImageLift` transports the output to exponent zero, applies a
given linear map there, and transports to the inducing exponents of the
included model. `MeromorphicFamily.exists_compThroughImage` uses this
construction with a linear left inverse of the fixed inclusion. Range
containment and injectivity give the intertwining equations for the lift.
The finite chart expansion of the first numerator gives a
finite sum of fixed input vectors for the second numerator with entire
coefficients. The second numerator is weakly entire on each of these
vectors, so `MeromorphicFamily.exists_of_weaklyEntire` assembles the
composite numerator with the product denominator. The hypotheses include
continuous exponent maps for the source and final target, admissibility
of the constituent blocks of the two ambient targets, and a common point
where both denominators are nonzero.
