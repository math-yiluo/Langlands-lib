# Comparison with Laurent series on the two target diagrams

`pairedLaurentTransfer` starts with `ComparisonFields.laurent` for the
target quotient. The first label field is the target, and the second
is on Laurent series. `ComparisonFields.laurent_char` supplies the
prime and characteristic instances. With these and the two sets of
row inputs, `pairedSourceModels` constructs unramified families with
exactly the diagrams of the given target families.

Apply `equalCharPairedTransfer` in the direction from the second label
field to the first. The bound on the splitting quotient was needed for
construction of the models. The paired bound alone suffices for this
comparison. Replace the measures on the source by the systems it
produces. `withMeasures_unramified` preserves the unramified condition,
and the diagrams do not change. The two fields are in the same
universe, so the same universal ordinary kernel and toral integrality
hypotheses apply in both. This gives the equalities for the reduction
measures and the implication from the integral identity.

For a pair with the original target measures, use coverage in
`PairedMatching` to select a source parameter matching the first
target parameter. Its image under the source comparison map already
has paired measures. `pairedAtTransfer` identifies its match with the
second target parameter in the sense of the matching relation and
gives one positive scalar for the two original target values.
