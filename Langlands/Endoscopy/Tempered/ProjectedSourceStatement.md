# Paired operators on outer averages

`ProjectedSourceStatement` gives the source trace calculation for AGIKMS, Remark D.2.2. The connected representatives may account for other representations related by the outer involution. Comparison of the paired maps is part of the data, since equivalence of the underlying representations alone does not identify the twisted traces.

## Selection and counts

Fix the packet-table row, its word, the involution $c$ on the open identity subgroup $H$, and the specified pullback Haar measure on $H$. Assume $H$ locally compact and the measure Haar. For a finite family of paired operators $(R_i,B_i)$ with counts $m_i$, `OrbitSelection` chooses a tag $d$ for each $i$ and an equivalence from $R_i$ to $Y_d$ or to $Y_d\circ c$ carrying $B_i$ to $T_d$. The sum of the $m_i$ having a given tag is the same positive $n$ for every tag. No uniformity on individual members of the orbit is needed. The interpretation in terms of a selection of representatives requires the given tags to realize that selection.

`SourceSelection` uses one of two sets of local data, each retaining the nonvanishing hypotheses of `LocalDetection`.

* In `Detection`, use the fixed diagonal blocks in the resolution of the restricted full inductions. Their counts are `S.count`. Exchanged blocks with zero diagonal contribute nothing.
* In `TwoCoset`, use the connected induction `piece` of each residual occurrence, with its operator on sections. Its count is the ambient index $q=2$ because the two cosets give the same contribution on an averaged test.

## Formula

Let $f^+=(f+f\circ c^{-1})/2$. The statement implies `LocalDetection` and computes the packet-table operator on the zero extension of $f^+$ as
\[
   q^{-1} n \sum_d \operatorname{tr}(Y_d(f^+) T_d).
\]
Here $q$ is the ambient index, and the selected family is assumed admissible. In particular the multiplier is nonzero, and if $n=q$ it is one. For every simultaneous place with `SourceAt` for this row the same formula holds for its local operator evaluated at the image of $f$. The representation, paired operator, measure and averaged evaluation identifications of `SourceAt` are required. No stable distribution or matching assumption enters this calculation.

## Source

* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§1.5–1.6 and Appendix D.2, pp. 181–182, especially Remark D.2.2, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
