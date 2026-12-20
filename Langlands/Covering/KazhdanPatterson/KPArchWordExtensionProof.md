# Extending the covering word expansion to all tests

`kpArchWordExtension` proves `KPArchWordExtensionStatement`. This is a linear consequence of a square expansion and the spanning hypothesis on the left Haar correlations. It requires no estimate uniform in the test.

For each irreducible representation realizing a square factor, the integrated operator on a correlation is the adjoint product by `integrated_kpManifoldCorrelation`. The trace ideal is closed under linear combinations, so the operator is trace class on the entire span. Its trace defines the required linear form. The same argument gives trace class for the label operators. Compression to each closed summand and composition with each bounded word operator preserve trace class. Taking traces therefore gives linear forms for both the individual weights and the total word traces.

The proof propagates the word expansion by induction on the span. Addition uses the union of the two supports as a bound on the new support. On this union the same outside fibre criterion holds, and the pointwise maximum of the two bounds controls the traces of the Satake pairs. Scalar multiplication can only shrink the support. For zero one uses injectivity of the indexing map from the expansion at a single correlation. The `HasSum` identities add and scale, as does the formula for each selected weight. The empty word gives summability of all the weights, which restricts to the selected indices by injectivity.

Finally the label operator takes equal values on a correlation and on its projected square. At the label of a given index choose a finite test with nonzero coefficient. Equality of its compressed traces then gives equality of the two values of the corresponding linear form by cancellation.
