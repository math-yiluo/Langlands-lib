# Matrix regularity and existence of isolating tests

`similitudeIsolatingTestsExist` proves `SimilitudeIsolatingTestsExist`
with the prescribed realization charts. The hypotheses on the global tests,
the regular unit fundamental lemma and the prescribed norm pair are those
in that statement.

The main step is `similitude_separable_of_torus`. The center after scalar
extension is étale because it is obtained by base change from a separable
quadratic extension. By `similitude_separable_of_etale_chart` it suffices
to exclude nonzero commuting square-zero elements after extending to any
algebraically closed field. `similitudeAmbientExtension` identifies this
iterated scalar extension with direct extension from the number field.
The centralizer hypothesis gives polynomial rigidity by
`similitudePolynomialRigidity_of_torus`. The quadratic center splits over
the algebraically closed field, giving `geometricSimilitudeExchange` over
its polynomial ring. Hence `similitude_no_square_zero_of_exchange` applies.

`SimilitudeIntegralComparison.regular` specializes this result to each
coefficient field of the unramified model. The specialization applies the
inverse center chart followed by the corresponding projection. The entry
formula `base_algebra_entry` identifies this matrix with the required
factor of the model point.

Choose a basis of the cyclic extension and use
`SimilitudeIntegralComparison.cofiniteUnits_of_regular` to obtain matching
integral indicators outside a finite set. Finally,
`similitudeIsolatingTestsExist_of_cofiniteUnits` uses those indicators
in the construction of the isolating tests. This argument supplies the
outside unit comparison required in that construction.
