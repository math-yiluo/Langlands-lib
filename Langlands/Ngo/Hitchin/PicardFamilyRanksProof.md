# From fibre ranks to defect levels

`picardFamilyRanks` proves `PicardFamilyRanksStatement`. It identifies
the levels of a geometric defect function with the affine dimension
strata of a given family of Picard presentations. This is the rank
comparison used in the setting of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §§5.6.2–5.6.3 and 5.6.6 (pp. 100–101).

Fix a geometric point \(z\) of \(S\) and put \(m=\Delta(p(z))\).
Smoothness and affineness of the coefficient group pull back to the test
curve. The fibre of the given group family \(E\) has relative dimension
\(d\) over the geometric field. By hypothesis, the unframed affine rank
is \(m\) and this fibre maps to an unframed model by a smooth affine
homomorphism of relative dimension \(r\), independent of \(z\).
Applying `picardRankDimension` to this map gives the unique pair of ranks
\((a,r+m)\) with \(a+m+r=d\). Hence \(a+m=d-r\) in the natural numbers.

For a scheme point \(x\), take the geometric point over an algebraic
closure of its residue field. `affineDimension_of_ranks` converts the
geometric ranks into `HasAffineDimensionAt`. By extension invariance,
`deltaAtPoint_closedPoint` identifies \(m\) with the value of
`deltaAtPoint` at \(p(x)\). Uniqueness in `affineDimensionAt` gives the
equivalence for every possible index.

Finally, `affineDimensionAt` compares this property before and after
any base change \(q:T\to S\). At \(y\in T\) the test for affine dimension
\(r+n\) reduces by cancellation of \(r\) to the defect at \(p(q(y))\)
being \(n\). Extensionality gives the equality of sets of scheme points.
