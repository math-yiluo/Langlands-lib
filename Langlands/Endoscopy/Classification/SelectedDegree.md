# Degree induction with a selected proper presentation

This is a conditional assembly of the p-adic packet argument in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3, §§1.6 and 1.10. It uses the [pure rows](PureRows.md), [selected packet criterion](SelectedPackets.md) and [degree induction with earlier global fibres](PadicAssembly.md). The bound $N$ on the standard degree is arbitrary.

## Inputs and order of use

`SelectedDegree` has two fields at a fixed group index. Given the results in the tempered and co-tempered ranges, supply `MixedAt` for each remaining parameter. After obtaining all the local packets, supply `ProperAt` for each parameter. This second condition applies only at non-tempered keys outside the distinct good locus. It requires the general linear strings. In the co-tempered case supply either [an origin calculation](OriginInduction.md) or [a spanning calculation](SpanningInduction.md) with the ordinary induction trace statement. A normalized self-dual proper presentation already suffices for the first alternative. The mixed case uses the normalized induction obtained with the packet itself.

`SelectedPacket.unitary_of_proper` uses the two alternative calculations on the co-tempered range and the positive forms argument for selected packets elsewhere. The earlier fibre is required only on the positive-degree non-tempered distinct good locus.

## Induction and conclusions

`PadicCoPrinciples.selectedStep` assumes the conclusions in smaller degree. First use the tempered rows to obtain the restricted comparison, early packet data and the tempered stage. Use the auxiliary rows and co-tempered principles to obtain the co-tempered stage and conversions. Now `PureRange.selected` gives the local packets and their scalar relations. The positivity argument applies immediately off the global locus. With earlier fibres at this index, ECR2 extracts the needed identities and positivity holds for all parameters. The spectral comparison then gives the full conclusion. These last implications are retained in `PadicAt`.

`selectedBelow` runs this argument by well-founded induction strictly below $N$, using `PadicPrior` to supply the earlier fibres and then the spectral comparison. `selectedThrough` applies the local step at an index of degree at most $N$. At degree $N$ no final global comparison is needed for the local results.

`selectedKey` instead computes one `SelectedPacket`. At the bound, beyond the pure rows, this requires mixed data only for that parameter if it is mixed. Its unitarity implication also takes the corresponding `EarlierAt` and `ProperAt`. No other parameter of degree $N$ needs a mixed comparison for that implication. The geometric realizations and comparison principles in the hypotheses are separate mathematical inputs.
