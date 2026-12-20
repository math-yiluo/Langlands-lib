# The Aubert comparison for the local intertwining operator

`Langlands.Endoscopy.CoTempered.localAubertComparison` proves `LocalAubertComparisonStatement` of [the Aubert comparison statements](AubertComparisonStatement.md). This statement is the comparison of §6.3 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3: the claim in the proof of Lemma 6.3.2, printed p. 108, which rests on Corollary B.3.3 (1) and (2), printed p. 161. The source is `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

The proof applies `aubertComparison` from the module `Langlands.Endoscopy.CoTempered.AubertComparisonProof` to the given Aubert model `M` of the self-map `R.selfMap p z c` on the induction `R.ind p c`.

- If `M` has an ordinary piece, the first half of `aubertComparison` gives a constant $c'$ with `OrdinaryProportionality (R.selfMap p z c) M.B c'`. This is the left disjunct.
- If `M` has componentwise pieces, the second half gives a support decomposition `S` for `M.B` and constants `c'` with `ComponentwiseProportionality (R.selfMap p z c) S c'`. This is the right disjunct. The proof drops the further equalities of `S.space`, `S.swap` and `S.perm` with the given data.
