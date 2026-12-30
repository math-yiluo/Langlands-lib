# Original test comparison on designated components

This gives the support argument for comparing the stable sum of Arthur,
*A stable trace formula I*, §1, p. 21, with the regular transfer sum of
§4, p. 64, on tests carried by specific components. The auxiliary test
may be supported on just one tuple of components even when the full
stable class has other representatives.

`JointTest.SupportedOn` requires that a nonzero value of the joint
infinite test occur only in the specified components. The orbit
integrand stays in the components of the measured arguments. Those
arguments belong to the factors selected by the infinite pattern.
Hence a nonzero integrand would witness membership of the pattern in
the selected set. `off_component` proves that the integral vanishes
on its complement. `sum_selected` removes that complement from the
sum and `sum_transversal` reindexes the remaining sum using a point
of the stable class and local bijections with the transversals.

`Factors.ComponentPaths` requires the joint transfer paths only on the
selected patterns. The two tests may select different components.
`match_of_support` first restricts the sums by the support theorem and
then compares each pair of paths using a common ambient expression.
The quotients of the local normalization units have product one by the
assumed equality of total products. `stable_sum` uses coherent lifts,
the common measure ratio and membership of the restricted tests in the
test space to conclude equality on this regular stable class.

The support conditions, transfer paths and normalizations are inputs.
The argument does not assume that all components of the group coincide.
