# Combining trace tests that detect different classes

This auxiliary result for the ordinary spectral measure of Arthur,
*A stable trace formula I*, §3, pp. 45–46, (3.11)–(3.12), addresses
the passage from distributional to coefficient identities in §10,
pp. 144–146, Proposition 10.7. Restricting test operators to a finite
set of compact types can give a zero space at some labels. One may
therefore need multiple families to detect all classes.

`visible` is the set of labels where at least one test in a matrix
family has nonzero trace. `LocalData` imposes fullness of the
matrix images and distinctness of their kernels only on the visible
part of a given carrier. The family has an almost everywhere bound
on matrix size. Its traces are closed under conjugation, measurable,
individually essentially bounded and continuous after pullback to the
second countable parameter space.

For a measurable conull carrier covered by the parameters,
`LocalData.measurable` proves measurability of its visible part.
The nonzero loci of test traces pull back to open sets. A countable
subfamily covers the parameters over the visible labels, so on the
carrier visibility is a countable union of measurable conditions.
Visibility implies positive matrix size.

Both uniqueness theorems below also require the label space $X$
to be standard Borel. This allows the separating coordinates in
`MatrixSeparation` to recover measurable sets on the carrier.

`LocalData.unique` restricts the measure to this measurable part. Every
tested integral is unchanged since all test traces vanish off the
visible labels and the carrier is conull. The dimension descent in
`MatrixSeparation` now proves almost everywhere equality of the two
coefficients on the visible labels, given integrability and equality
of all their tested integrals.

`unique_of_cover` allows different test spaces and different size
bounds in a family indexed by an arbitrary type. If the visible sets
cover the carrier, a second countable subcover argument on parameter
space suffices to combine the almost everywhere equalities. This
proves uniqueness on the whole measure space. All matrix actions and
the covering property remain hypotheses.
