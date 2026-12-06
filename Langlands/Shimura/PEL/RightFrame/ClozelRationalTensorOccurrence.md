# Occurrence from the rational similitude tensor model

`ClozelRationalTensorModel.automorphicRealization` tensors the archimedean
factor with the complexification of the rational finite model. It uses the
finite comparison to identify this tensor product with the selected twisted
factor and then maps into automorphic forms. The comparison is equivariant
and injective. Together with the model's middle cohomology it gives the
cohomological finite-part occurrence.

The same comparison transports the algebraic CM scalar character action.
The multiplier norm twist is trivial on the unitary finite adelic subgroup,
so the selected nonzero unitary intertwiner survives the twist. Precomposition
with the finite comparison preserves its nonvanishing. The local occurrence
lemma then supplies the map for each given finite tensor factorization.

`clozelSimilitudeOccurrence_of_coefficient_uniqueness_rationality` assembles
these comparisons and the rational tensor model construction. It proves
`ClozelSimilitudeOccurrenceStatement` given the rational coefficient,
archimedean constituent uniqueness, and cohomological rationality propositions.
