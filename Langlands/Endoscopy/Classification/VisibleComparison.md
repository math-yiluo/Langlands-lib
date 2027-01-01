# From visible Hecke parts to the ordinary comparison

`Assembly.Spectrum` takes every isotypic part of the Hecke class specified
by the assembled global blocks and the Hecke transfer. `VisibleComparison`
uses this type for the parents of `VisibleCopies`, with their actual discrete
multiplicities. The additional data are the pair factors with signs, the
multiplicity-free supplementary packets with surjective pairing, an auxiliary
family and, in the even orthogonal case with all block degrees even, a
reflection on the parents with the local packet conditions of `CopyProducts`.
The maps `copies` and `parts` lift the reflection and record the parent and
the auxiliary count of each tuple.

`outside` is the sum of the auxiliary traces with these counts, and
`localTrace` is the product of the connected characters. The lemma `sum`
separates these two factors in the finite sum for one parent by applying
`VisibleCopies.sum` and distributing multiplication. It includes parents
with zero outside counts.

`FactorTests` requires adelic tests indexed by the auxiliary tests and the
variable identity tests. On each such adelic test the individual character
must equal the product of `outside` and `localTrace` times a common nonzero
scale, `componentFactor` and $2^{|\operatorname{Option}(T.V)|}$. The scale
can depend on the auxiliary tests. `expands` then computes the expansion on
full rows by `CopyProducts.Parts.expands`, taking the identity tests obtained
by projection and reflection averaging.

`Matched` requires `Assembly.StableTest` for the same adelic tests and the
unshifted transfer terms multiplied by the same scale. Given an
`OrdinaryAverage`, `connected` applies `OrdinaryAverage.evaluates` and uses
`FibreRows.connected` to compare the two sums on the whole spectrum. This
step performs the Arthur shift and cancels the nonzero scale.

For even orthogonal groups with every block of even degree, `ordinary`
uses `CopyProducts.projected` and `ProductData.ordinary`. It obtains the
ordinary product identity on all tests assuming also the zero trace rows,
the principal kernel and strictly lower-degree first character relations.
The construction is conditional on the spectral data, the individual
character factorizations, the matched tests and the ordinary average.
