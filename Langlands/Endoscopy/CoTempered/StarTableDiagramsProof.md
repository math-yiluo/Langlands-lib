# Proof of the Jacquet diagram criterion on the packet table

`starTableDiagrams` proves `StarTableDiagramsStatement`, with the same universe parameters `t v k i g r o a w u z`. The statement is the table form of the comparisons in [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix C, Lemma C.3.1, Proposition C.4.1 and Corollary C.4.2, pp. 170–174. The proof is an assembly: it reads every `StarTableDiagrams.Factor` of the given closed collection as a `StarJacquetFactor` of the spectrum `B.S`, checks the hypotheses of `StarFactorDiagramsStatement` for the image collection, and applies that statement once. All auxiliary declarations below are private to the module.

## The smaller degree

* `StarTableData.degree_sum`. For a key $x$ whose parameter has no bad part, the degree of $x$ is the sum of `(B.P x).family.dim j` over the good occurrences $j$, the indices in `(B.P x).I`. This is the table field `PacketTable.degree`, after expanding `Catalog.dimension` over the blocks with the bad part zero.
* `StarTableData.degree_le` in `StarJacquetTableProof`. For a `TableShortening` $C$ of an occurrence $\sigma$, the degree of `C.key` is at most that of `σ.key`. Both parameters are good (`TableShortening.good`, `TableOcc.good`), so `StarTableData.degree_sum` applies to both. By `JordanShortening.before` and `JordanShortening.after`, the dimension at a target occurrence $j$ is the dimension at the source occurrence $f(j)$ with its label replaced by `shortenLabel`. This replaces the length $d$ of a copy of $(\rho,d)$ by the truncated difference $d-2$ and leaves every other label unchanged, so the target dimension is at most the source dimension. Summing over $j$, rewriting as a sum over the image of the embedding $f$ (`Finset.sum_map`) and enlarging to all source occurrences gives the bound. Consequently `C.key` lies in the degree range whenever $\sigma$ does.
* `count_eq`. The count of $(\rho,d)$ in `σ.param M` equals the number of source occurrences whose row label is $(\rho,d)$. This uses `TableShortening.source`, which identifies the labels of `σ.key` with the row labels, and `Multiset.count_map`.

## Data at the keys in range

`AtKey D x` collects, at one key $x$: vanishing of the Arthur element `(B.P x).sArthur`, `D.ECR2 x`, `B.PairingBijection x`, multiplicity freeness of `B.packet x`, `B.Independent x`, and, when the group of $x$ is even orthogonal, `B.S.ComponentTests` together with a determinant twist `d` and an action `B.Action x d`. `RangeData D N` asks for `AtKey D x` at every tempered key of degree at most $N$.

`rangeData` proves `RangeData (L.transfer K) G.degree` from the hypotheses of the statement. At a tempered key `H.key φ` of degree at most that of $G$, `LocalSystem.ComponentTemperedInput` gives `L.Character H φ` and `ComponentTemperedSubset`.

* The first component of `Character`, `Paired`, contains `Presents`. With temperedness, `PacketTable.sArthur_eq_zero` gives the vanishing Arthur element.
* The last component of `Character` is ECR2.
* `StarTablePairings` gives the pairing bijection.
* `PacketTable.componentSubset_iff` turns `ComponentTemperedSubset` into multiplicity freeness.
* The second part of `LocalIndependenceStatement` gives independence.
* In the even orthogonal case `PacketTable.splitComponentTests` gives the component tests, and the hypothesis `EvenAction` gives a determinant twist with an action.

## Reading a factor

`readFactor` turns a `Factor` $b$ into a `StarJacquetFactor` of `B.S`. Its parameters and packets are those of the table at `b.x` and `b.y`. Its operator is `jac b.ρ b.d` on `TableIrr B`, with the fibers `tableFiber B` of the two groups as embeddings. The selected copies, the stable subspace, the scalar and the identities `sign`, `top` and `above` are copied from $b$, since `StarTableTests.vec B x` is by definition the packet sum through `tableFiber`. The target packet is multiplicity free by `AtKey` at `b.y`. The marked target occurrence `index` is an occurrence whose pairing is the trivial character $1$, which exists by surjectivity of the pairing at `b.y`.

## Splits give ordinary transfers

`transfer` turns a `Split D Z x y J copies s s'` between two keys with `AtKey` data into a `StarJacquetTransfer` between the images under `readFactor` of the two chosen factors $n$ and $p$.

1. `StarTableTestsStatement`, applied to `LocalIndependenceStatement` and the pairing data `A₀` of the split, gives one family $T$ of simultaneous transfer tests.
2. `StarTableTests.Endpoints` holds at $(x,s)$ for the packet sums at `n.x` and `p.x`, and at $(y,s')$ for those at `n.y` and `p.y`. The four key equalities of the split identify these keys with the negative and positive keys of `choice D x s` and `choice D y s'`. The four Arthur elements vanish by `AtKey`.
3. At $(x,s)$ the concentration part of the test statement, with `Concentrated` from the split, gives `Graded` and `Other`. Its tensor part, with `Tensors` at $(x,s)$, gives `Matched` at the source. At $(y,s')$ the tensor part gives `Matched` at the target.
4. `StarOrdinaryTransferStatement`, applied to `StarTransferTestsStatement`, $T$, the endoscopic data `side D x s` and `side D y s'`, the two order equalities of the split and ECR2 at $x$ and $y$, gives the transfer.

## The recursive family

`kind_of_family` shows that two keys in the same family have groups of the same kind, through `PacketTable.kind` and `PacketTable.group_eq`, by cases on the two indices.

In `starTableDiagrams`, let $Z$ be the closed collection given by `StarTableDiagrams.Row` and let $h$ be `rangeData`. For every factor $b \in Z$ with more than one selected copy, the image `readFactor h b` satisfies `StarJacquetFactor.Step` for the image of $Z$:

* `induce` is the cuspidal derivative partner from `Closed`.
* Multiplicity freeness and injectivity of the pairing at the source, independence at both keys and the even orthogonal component data at the source come from `AtKey` at `b.x` and `b.y`.
* For the twist comparison, assume that the group of `b.y` is even orthogonal. By `kind_of_family` and `b.same`, so is the group of `b.x`. `EvenAction` at both keys gives determinant twists with actions, and the regularity hypothesis gives Haar regularity at both keys. The second part of `StarJacquetTwistStatement`, applied to the Jacquet data with `TableJacquetData.Signs` and `TableJacquetData.Actual`, at power `b.copies.card` gives `TwistComparison` for the divided coefficient `coeff (jac b.ρ b.d) b.copies.card`, which is the coefficient `StarJacquetFactor.D` of the image factor.
* For the one-negative-copy recursion, take a vector $s$ with exactly one selected negative copy. `Closed` gives $s'$ with the same determinant and a `Split`, and `transfer` turns it into a `StarJacquetTransfer` between image factors.

`StarFactorDiagramsStatement`, applied to `StarDerivativeBoundStatement`, `StarSplitDerivativeStatement` and the image collection, gives a set $T$ of scalar data with `ScalarDatum.Recursion` and a comparison for every outer transfer. The source `σ.key` is in range by hypothesis and `C.key` by `StarTableData.degree_le` in `StarJacquetTableProof`; both are tempered. For each source vector $x$, `Row` gives a `Split` from `σ.key` to `C.key` at $x$ and `project C.row.f x`, and `transfer` turns it into a `StarJacquetTransfer`. Independence and the even orthogonal component data at `σ.key` are the remaining inputs of the comparison. It returns a `JacquetDiagram` for `coeff (jac ρ d)` at the number of selected copies. By `count_eq` this number is `(σ.param M).count (ρ,d)`, so the coefficient is `TableShortening.matrix`. The same $T$ serves every $x$, which is the conclusion.

The hypotheses $2 \le d$, $(\rho,d) \in$ `σ.param M` and that `σ.key` and `C.key` are in the same family are not used in this proof.
