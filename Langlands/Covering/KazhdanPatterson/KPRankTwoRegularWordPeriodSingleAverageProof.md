# Mixed words and the truncated periods with one split average

`kpRankTwoRegularWordPeriodSingleAverage` proves
`KPRankTwoRegularWordPeriodSingleAverageStatement`.

Apply `kpOrdinaryWordConvolution` to the smooth kernel, then transport
continuity and compact support back along the adelic homeomorphism.
Use `kpLabelConvolutionWord` for the inserted covering kernel. The latter
retains the anti-genuine law and the infinite factor $b$. In particular,
nonvanishing of this kernel at a product forces nonvanishing of $b$ on
its infinite factor.

The two instances of `kpTraceNormalizedSplit_test` give compactly
supported continuous functions on the norm-one group and the quotient
of the cover by the split centre. `kpJointFullLinearTest_normalized`
identifies the first one with the ordinary joint test after one average.
`kpRankTwoRegularWordOrbit` supplies orbital balance for these functions.
`kpRankTwoRegularSupport` gives regular power support on the ordinary side,
regular support on the cover and the required anti-genuine law on the
quotient.

Consequently `kpRankTwoRegularPeriod` gives a limit for each sufficiently
large finite set of places. The expression tending to these limits is
independent of the set, so uniqueness makes the constants eventually
equal. Multiply by $M=\mathrm{jointMomentScale}(V,l)z$. The scaled
ordinary diagonal integral equals `ordinaryJointPeriod` evaluated on the
original source $a$, by the split average identity above. Distributing
$M$ gives the claimed cover multiplier and slope, also when $M=0$.
