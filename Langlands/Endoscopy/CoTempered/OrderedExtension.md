# Normalization on full matching tests

In Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets* (arXiv:2410.13504v3, §1.10, p. 30),
the twisted endoscopic identity on matching Levi tests normalizes the
paired extension. The proof of Lemma 6.3.1 (§6.3, pp. 106–107) checks the
same identity by separating factors. `OrderedExtensionStatement` is an
internal specialization of this normalization to the cycle comparison.

The first assertion concerns a finite product of local groups. Fix the
identification of the product with $H$ and the weighted families of
irreducible classes on its factors. Two realizations in the sense of
`OrderedCycles.Realizes` give the same three-factor distribution
`OrderedNormalization.Family.full` with any fixed positive and negative
families. This assertion allows repeated occurrences.

For the second assertion, keep the actual operator family, residual
component, ordered cuts, residual rational chart and geometric cycle row.
`OrderedExtension.Normalized` requires a full rational transfer datum over
the same field, maps from the two Levi test spaces to its tests and a
realization of the product family. Whenever the images match under
`Transfer.Matches` and the endoscopic test has the specified support,
the original `LeviIndex.pointTrace` must equal the full target character
on that test. This is an explicit hypothesis on the chosen extension.

The geometric hypothesis uses one homeomorphism reading the prescribed
cycle entries. For every pair of tests with the indicated target support
there must be residual representatives for their slices such that
`OrderedMatching.Charts` holds for the two full test images. It includes
the source multiplier `LeviIndex.ratio` in the full quotient comparison.

Assume characteristic zero and the ordered orbital, full orbital and
matching comparisons. Then `OrderedCycles.Equation` holds. It uses every
realization of the given product, every compatible coordinate map and any
slice representatives satisfying its hypotheses. The reduction uses
uniqueness of the entries, independence of the raw sums from those
representatives, and full matching by integration in the product
quotients. It does not construct the original extension or the geometric
charts.
