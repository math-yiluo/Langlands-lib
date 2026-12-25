# Swapped presentations with component-tempered input

`componentSwapAssembly` proves `ComponentSwapAssemblyStatement` from the
statements collected in `ComponentSwapAssemblyLemmas`, the two general linear
group statements `EqualExponentStatement` and `CoTemperedRowsStatement`, and the
data in the hypotheses. It follows the proof of `swapAssembly`
(`SwapAssemblyProof`). The difference is at the two normalization steps.
`ComponentSwapAssemblyLemmas` does not contain `SignedNormalizationStatement`, and
the tempered hypothesis is `LocalSystem.ComponentTemperedInput`. The proof
therefore derives `Normalized` and `ResidualScalars` directly from the signed
Levi trace `PacketTable.Transfers.Operators.leviSignedTrace`.

## Auxiliary lemmas

* `signedOfSimple`. Let $p$ be a presentation whose residual key has ECR2 and a
  multiplicity-free packet, and suppose `SignedData R p` holds. Then
  `Normalized R p` and `ResidualScalars R p` hold. The signed data supply the
  twists, the Levi factors, the signed lifts, the involutions and the product
  identities. Multiplicity freeness says that two occurrences with the same
  support point are equal. In particular they have the same pairing, which is
  the last hypothesis of `leviSignedTrace`. Its fourth conclusion,
  `ExtensionMultiplicative`, completes the unit laws to `Normalized`. Its first
  conclusion, the scalar identity, evaluated at the identity Weyl element gives
  `ResidualScalars` by `ScalarAt.one_apply`.
* `residualRange`. If $x$ is in range and the residual parameter of $p$ is
  co-tempered, then the residual key is in range. With no GL blocks the
  residual key is $x$ (`Presentation.empty`). Otherwise each block contributes
  a positive dimension, so by `Presentation.balance` the residual degree is
  strictly smaller than the degree of $x$, hence than that of $G$.
* `temperedSimple`. For a tempered key of degree at most that of $G$,
  `ComponentTemperedInput` gives the character identities, among them ECR2. It
  also gives `ComponentTemperedSubset`, whose bijectivity of
  `toSupport` yields a multiplicity-free packet.
* `inRangeECR`. A key in range has ECR2. At the index $G$ itself this is the
  hypothesis on co-tempered parameters. At smaller degree it is the second
  component of `LocalSystem.PacketInput`.
* `assignedSimple`. A key $y$ in range has a multiplicity-free packet. The
  original key of the swap in the Aubert row `U.source y` is tempered, so its
  packet is multiplicity free by `temperedSimple`. `PacketTable.Swap.old_simple`
  passes this to the old labels. `U.Assigned` gives an equivalence $e$ of
  occurrences with label of $e(j)$ equal to the dual of the old label of $j$.
  Since the duality `U.J` is injective, simplicity passes to the packet of $y$.

## Factorization and normalization

The block parameters are formed from the field representatives and
`SwapAnalysis.dual`. `ChartCatalogStatement` is applied with
`SwapAnalysis.lift`, `SwapAnalysis.ground` and `StandardRange.sign`.
`ChartFactorizationStatement` then gives `Factors` and shows that the residual
parameter of every presentation in range is co-tempered. For $x$ in range and a
presentation $p$, the residual key is in range by `residualRange`. It has ECR2
by `inRangeECR` and a multiplicity-free packet by `assignedSimple`.
`signedOfSimple`, applied with `SwapAnalysis.signed`, gives `Normalized` and
`ResidualScalars`.

## The swapped presentation

`FieldExchangeStatement` gives a permutation $\sigma$ of the blocks that
realizes `SwapAnalysis.closed`. `SwapPresentationStatement` is applied to
$\sigma$, the linear independence from the chart catalog and the two component
maps of `SwapAnalysis.component`. It gives a presentation $q$ of the original
key of the row `U.source x` with as many blocks as $p$ and residual key equal to
the original key of the residual row. It also gives the block formula and the
alignment of restrictions. The block formula is the hypothesis of
`SwapAnalysis.compare`, which gives a `SwapComparison`.

`SwapComparison.images` takes the images for all splittings from
`FullActionStatement` or from the second part of `TerminalActionStatement`,
following the alternative in `SwapComparison.induction`.
`SwapComparison.geometry` puts these into a `SwapGeometry`.

## The one-block case

If $p$ has one block, $q$ is normalized. Its residual key is the original key
of the residual Aubert row, so it is tempered and its degree is at most that of
$G$. `temperedSimple` gives ECR2 and multiplicity freeness, and `signedOfSimple`
applies with `SwapComparison.signed`. `SwapComparison.reflection` keeps the
comparison pieces and descends endomorphisms on each Aubert model with
`SwapComparison.descend`. Descent uses `AubertEquivarianceStatement` when
restriction is surjective or equivariant at an outside representative, and the
first part of `TerminalActionStatement` for a terminal functor. This gives
`SwapGeometry.Reflection`.
