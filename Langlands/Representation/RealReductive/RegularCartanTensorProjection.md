# Central projection of a tensor character on a regular Cartan slice

`cartanSliceHighestWeightCharacter` transports the highest-weight character
of the chart Lie algebra to the enveloping center of the group. The
comparison with the Verma scalar follows by applying both scalar-action
formulas to the same nonzero highest-weight vector.

Suppose a locally conjugation-invariant character has a finite normalized
exponential expansion in a regular Cartan slice. For a finite-dimensional
tensor factor with a Cartan weight basis, its trace on the slice is a sum of
exponentials. The coefficients are the diagonal entries of the action of
the base point, and the exponents are the Cartan weights.

`mul_cartanSliceDenominator_of_isLocalTensorCharacterDerivative` combines
the two expansions by adding these weights to the exponents of the
character. A central derivative that has value one at the selected central
character and zero at all other occurring characters retains precisely the
corresponding terms in the numerator at the base point. The proof applies
the regular Cartan radial formula to a smooth compact test representing the
product germ. This is the local central selection calculation of Knapp
(1986), §X.9.
