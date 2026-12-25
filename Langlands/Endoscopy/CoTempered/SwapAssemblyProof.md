# Assembling the two inductions

`swapAssembly` proves `SwapAssemblyStatement` from the statements collected
in `SwapAssemblyLemmas` and the data specified there. The proof only
combines these statements; it adds no new mathematical input.

## Factorization and normalization

Use the character formula in `SwapAnalysis.dual` to form `BlockParameters`
on the given field representatives. The agreement of the quadratic and Weil
extensions on triviality (`SwapAnalysis.lift`), the common Weil coordinates
(`SwapAnalysis.ground`) and the invariance of the type of each block under a
change of rank (`StandardRange.sign`) are the hypotheses of
`ChartCatalogStatement`, which gives the catalog conditions. Apply
`ChartFactorizationStatement`, with the two general linear group
statements, the presentations of the local system and `ChartAnalysis`, to
this catalog. This proves `Factors` and shows that every residual key of a
presentation in range is co-tempered. The co-tempered branch of
`SignedNormalizationStatement`, with the signed data in
`SwapAnalysis.signed`, now gives `Normalized` and `ResidualScalars`.

## The swapped presentation

`FieldExchangeStatement` gives one permutation of the blocks that realizes
the closure condition `SwapAnalysis.closed`. Linear independence of the
block characters at each key is part of the same chart catalog. Apply
`SwapPresentationStatement` to this permutation and to the two component
maps of the assigned family supplied by `SwapAnalysis.component`. This
produces a presentation \(q\) on the tempered side, an equality of its
residual key with the original key of the residual Aubert row, the block
formula for \(q\) and the alignment of restriction maps. The block formula
selects `SwapAnalysis.compare` for this very pair of presentations.

`SwapComparison.images` uses either the full finite-length action
(`FullActionStatement`) or the second part of `TerminalActionStatement` on
each assigned residual correspondence. Both yield images for all
splittings. `SwapComparison.geometry` incorporates these images into the
common presentation, which is the `SwapGeometry`.

## The one-block case

To normalize \(q\) when there is one block, rewrite its residual key as the
original key of the residual Aubert row. This gives the degree bound and
temperedness, so the tempered branch of `SignedNormalizationStatement`
applies with the signed data in `SwapComparison.signed`.

Finally, `SwapComparison.reflection` retains the given comparison pieces
and uses `SwapComparison.descend` on the corresponding Aubert model.
Surjectivity of restriction, or equivariance at an outside representative
of an index-two subgroup, gives descent of endomorphisms by
`AubertEquivarianceStatement`. The component equation for a terminal
functor gives it by the first part of `TerminalActionStatement`. The
comparison on the whole induction therefore holds for the same \(q\) as in
the splitting construction, which is `SwapGeometry.Reflection`.
