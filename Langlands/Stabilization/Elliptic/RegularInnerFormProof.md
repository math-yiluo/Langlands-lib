# Strongly regular elliptic classes and a quasi-split inner form

The proof applies `regularInnerForm_of_inputs`. The theorem `quasiSplitInnerIdentification`
provides the quasi-split inner form and its identification with the given group
over the algebraic closure. The theorem `innerStrongRepresentativeExistence` supplies a
rational representative of the corresponding geometric class on the quasi-split
form. The theorem `innerCentralizerTransport` then transports the centralizer
torus back to the given group over the ground field.

The remaining inputs are `Singular.innerFundamental` for the fundamental group
comparison, `Singular.GeometricTwist.geometricTwist` for the geometric inner
condition and `Singular.centreTransport` for the group factors.
