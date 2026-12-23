# From two blocks to a sum over places

For a finite set $S$ of places, `placeExpansion S D b` is
$$
  \sum_{i\in S}D_i\prod_{j\in S\setminus\{i\}}b_j.
$$
This is the inner expression for a fixed distribution argument in James Arthur, *A stable trace formula III. Proof of the main theorems*, §2, pp. 22–23, (2.6) and (2.7). The calculation uses the binary formulas of *On the transfer of distributions. Weighted orbital integrals*, pp. 43, 55–56, (4.6) and (6.1)–(6.3′).

`placeExpansion_insert` separates the term with distinguished place $i$ from all terms having the ordinary factor $b_i$. The induction in `placeExpansion_of_binary` keeps a chosen place $o$ in the remainder at every step. This permits taking $o$ archimedean, so the partitions required by the binary identities have a singleton and a nonempty block containing an archimedean place. The induction only needs the condition on the smaller block when $b_i\ne0$.

A `SplittingTable` records values for a fixed argument and test on blocks of places, indexed also by the ambient Levi space. At the initial Levi $a$ its values on nonempty blocks are products of ordinary factors. Only the splitting identities on the indicated partitions are required.

* `SplittingTable.difference` applies `geometricSplit_sub` to tables satisfying (4.6) and (6.2) and agreeing at proper ambient groups. The distinguished factor is the difference of their singleton values at the whole group.
* `SplittingTable.principal` uses (6.3), assuming the two extreme quotient orders are one. On blocks containing a fixed unstable place $u$ it requires vanishing at proper ambient groups. One block at each split contains $u$, so `geometricSplit_stable` applies. If $u$ is removed, its singleton value at $a$ is zero since $a$ itself is proper. The term requiring further induction then vanishes.
* `auxiliary_placeExpansion` iterates (6.3′) directly with no hypothesis of instability.

These are implications from the binary laws and proper-group hypotheses. The cited binary laws concern regular arguments. The finite-set proofs work equally for any singular arguments for which those inputs hold. They do not establish the analytic inputs or identify the tables with distributions.
