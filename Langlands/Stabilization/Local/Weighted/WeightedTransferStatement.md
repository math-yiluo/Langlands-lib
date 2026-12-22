# How transfer acts on the two parts of the expansion

`WeightedTransferLaws` isolates the first step of the expansions in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.2.4–6, pp. 263–268. In the notation of `WeightedTransfer`, let $H_m$ denote the finite transferred sum with source index $m$.

For each entry assume a weighted expansion of $S_i$ with top term $h_i$ and proper sum $R_i$. The centers on both sides are finite. Assume that the matching rows approach the specified center on the original side as the target regular indices approach their center, and that the matching regular locus detects locally vanishing target tests. These are `RowsNear` and `Detects` in `OrbitalGerm`.

* The expansion of $H_m(S)$ has top term $H_m(h)$ supported on the original center and proper sum $H_m(R)$.
* Given the ordinary expansion of $I$ with top term $g$ and proper sum $P$, the stable subtraction $I-H_1(S)$ has top term $g-H_1(h)$ and proper contribution $P-H_1(R)$.
* Replacing any top representatives by maps equal on a neighborhood gives the same germs. If all the input top terms vanish near the source center, both resulting germs vanish there, as in the proper Levi case of II.2.4(2).

These conclusions precede the regrouping of the proper sums over intermediate Levi data in II.2.5 and II.2.6. In particular they give no stability assertion for the new top term. The filter on the source may already restrict to stable distributions of equisingular support.
