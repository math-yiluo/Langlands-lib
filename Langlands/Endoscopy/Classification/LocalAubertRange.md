# Co-tempered character relations with subgroup indices

[Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3) use component indices in §1.6 (pp. 21–22) and §1.10 (p. 31). Theorem 5.4.1 (§5.4, pp. 102–103) uses the tempered packets of Hypothesis 5.1.1 (p. 97) to treat the character part of Theorem 1.10.5 (p. 33). `LocalAubertRangeStatement` is a conditional application on one local system. It relates the two induction ranges and changes the coordinates of the virtual transfer inputs as well as of the resulting character identities.

## Which tempered packets enter

`PointCharacter` requires the pairing and both character relations. `PointRelations` adds the intertwining relation. The prefix `Point` indicates that the denominator is the actual index of the prescribed subgroup of points. Fix an ambient group index $G$ and write $N$ for the degree of its dual standard representation.

* `PointPacketInput` asks for relations at the tempered parameters of $G$ and all parameters in strictly smaller degree, as in Hypothesis 1.10.4 (p. 32).
* `PointTemperedInput` asks for characters and the tempered subset condition at the tempered parameters of **every** group of degree at most $N$. It contains no intertwining premise.
* `Supplement` asks for that subset condition throughout this range, plus the tempered character input at the other groups of degree $N$. Given `PointPacketInput`, this supplement is equivalent to `PointTemperedInput`. In smaller degree one can specialize the all-parameter input, and at $G$ one already has the two tempered identities.

`LocalSystem.row` changes only the matching coordinates as in [LocalIndex](LocalIndex.md). Assuming `TrivialEndpoint` on each table, `PointRanges` identifies the two point hypotheses with the corresponding row inputs and with `Hypothesis1104` and `Hypothesis511` for the row claims. In simultaneous induction `Below` and `Early` for those claims supply both the packet input and the supplement, by the boundary of [LocalBoundary](LocalBoundary.md). Thus the application from the packet hypothesis records exactly the extra tempered information it uses. It does not infer the subset condition from the character relations alone or require the later steps at degree $N$.

## The two virtual transfers

For a source row $X$, duality $J$, component representative $s$ and full test $f$, `pointSum` is

$$V_X(s,f)=[G:G^\circ]^{-1}\sum_j\langle\bar s,\pi_j\rangle\,J.\mathrm{virtual}(P,s,\pi_j,f).$$

Here $G$ denotes the realized group of the row. The pairing is the source pairing before translation by the Arthur element. `PointPrincipal` identifies the twisted distribution $T$ on matching tests with this sum at zero. `PointEndoscopic` equates the supported sum to the product of two `pointSideSum` values at zero, positive first and negative second. Each uses the parameter of the chosen **twisted** key, with its own subgroup index. The complete representative and support condition remain in the ambient sum.

The degree and Deligne action comparison in [LocalFactors](LocalFactors.md) supplies `Closed` under `DeligneTwist` at the ambient table, including cases where a factor has degree $N$. Under `Virtual` the two virtual transfer assertions are equivalent to the corresponding row assertions of [LocalAubert](LocalAubert.md). If $c_H$ is the row index divided by the subgroup index, the row matching relations use $c_G^{-1}$ on the principal connected test and $c_G/(c_{H^+}c_{H^-})$ on the endoscopic tensor. These changes account for split $\mathrm O_0$ even as just one of two factors. The twisted test and $T$ are unchanged.

## Conclusion and remaining inputs

For the same family and twisted distribution, assume `PointTemperedInput`, assignment of the constructed packets, the sign identity `Star`, both point virtual transfers and `Normalized` in addition to the preceding realization hypotheses. The conclusion gives the prescribed pairing, the two character relations in each normalization and multiplicity freedom on the original table. Any two matching factor tests for one supported full test have equal point products. The virtual comparisons, assignment, signs, normalization and realization of the transfers are inputs to this implication. It uses neither Hypothesis 4.4.2 nor the co-tempered intertwining conclusion.
