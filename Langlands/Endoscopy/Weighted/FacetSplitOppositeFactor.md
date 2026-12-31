# The opposite factor criterion from the split Lie filtration

`oppositeFactorFixer_of_splitLattices` proves `OppositeFactorFixerStatement`
assuming `KPLieGaloisTransportStatement` and `FacetTameSplitFullLatticeStatement`.
The statement concerns a relative root element moving the chart position.
For every opposite factor pair for this element, the right factor fixes
the position.

Choose the building assignment from `bruhatTitsCompletionCertificate`.
For the prescribed maximal split torus in the chart torus, apply
`exists_aligned_fixer_of_splitLattices` of `FacetSplitAlignment`.
This supplies a point with compact stabilizer equal to the chart fixer
and a conjugation that places both the apartment and the torus correctly.
The apartment axioms follow from validity of the assignment.
`Chart.KPFixerAt.fixes_rightFactor` in `FacetAlignedOppositeFactor` now
gives the assertion by the building's rank-one valuation property.
