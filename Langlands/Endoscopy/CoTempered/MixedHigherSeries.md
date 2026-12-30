# Commutation above the endpoints of a segment

`MixedHigherSeriesStatement` isolates the higher Jacquet operations used for the string in [AGIKMS, §7.6, p. 132](https://arxiv.org/abs/2410.13504v3). It is a consequence of the unprojected composition series of `StarPairSeries`. The equality concerns semisimplified constituent vectors.

Fix a table over a nonarchimedean local field. Suppose the segment labels are attached as in `SegAttached`, the label $\rho$ has positive rank, the table satisfies `Tower`, and the Jacquet operators are actual multiplicity operators. For any `EndSeries` with endpoint labels $p,q$ and induction operator $A$, the projection $J_{\rho,e}$ commutes with $A$ whenever $e$ differs from both labels.

In a `PairSeries` at $d$, the endpoint labels of the full segment and both single deletions belong to $\{d,d-2\}$. The same holds for the interior when its series is supplied. At $d=2$ the interior operator is the identity. Thus $J_{\rho,e}$ for $e>d$ commutes with all four operators. The conclusion includes the positive deletion used in `MixedSelectionTable.Segment` and applies beyond the end of the higher string as well.
