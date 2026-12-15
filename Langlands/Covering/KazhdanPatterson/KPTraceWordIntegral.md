# The integrated action of an inserted word

`kpTraceSplitCut` combines `kpTraceNormalizedSplit` with
`kpTraceCutoffAverage` on the centre of the second factor. Both the split
normalization and the cutoff stay fixed when the input test changes.

`kpTraceInsertWord.integral` applies this operation to a word of averages
and integrates the result in an isometric representation. At a vector with
continuous orbit, the result is the ordered product of the local operators
applied to the vector obtained with the original test. Each local operator
is assumed to act by the indicated integral using the second component of
the translating element.

The proof upgrades the action maps to bounded linear maps using the norm
identity. Induct on the list, treating the empty product as the identity.
The tail has a continuous compactly supported test by `kpTraceInsertWord.test`.
The same properties hold after the split integral and cutoff by
`kpTraceNormalizedSplit_test` and `kpTraceCutoffAverage_compact`. Thus
`kpTraceInsert.split`, `kpTraceInsert.cut`, and `kpTraceInsert.integral`
move the head of the list successively through all three integrals, placing
its operator on the left of the product for the tail.
