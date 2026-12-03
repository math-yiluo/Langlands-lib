# Connected reductivity of the rational unitary group

`CentralSimpleUnitaryData.rationalUnitaryGroupScheme_isConnectedReductive` proves connected
reductivity over `ℚ` for `D.rationalUnitaryGroupScheme` with Harris signature charts `C`.
The group is the scheme-theoretic multiplier kernel of the rational similitude group.

The proof applies `isConnectedReductive_generalLinear` at each real embedding of the totally
real field to the corresponding copy of `GL_n` over `ℂ`. The set of real embeddings is finite,
so `isConnectedReductive_pi_of_isAlgClosed` gives connected reductivity of the product.
`D.directComplexUnitaryGroupSchemeIso C` transports the result to the complex base change of
the rational unitary group. `IsConnectedReductive.of_fieldExtension` reflects connected
reductivity along `ℚ → ℂ`.

This is an internal consequence of the actual complex splitting in
`Langlands.Shimura.Unitary.ComplexUnitaryComparison` and the finite-product and field-descent
results in `Langlands.GroupScheme.Reductive.FiniteProducts` and
`Langlands.GroupScheme.Reductive.SemisimpleFieldReflectionProof`.
