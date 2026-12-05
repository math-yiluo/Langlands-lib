# Flow matrices of a refinement under a permutation

This module is pure combinatorics of block shapes. Let \(B\) be a block shape of \(r\) (an ordered
composition of \(r\) into consecutive blocks), let \(S\) be a refinement of \(B\) (a block shape
\(S_i\) of every block \(i\) of \(B\)), and let \(C = B.\mathrm{flatten}\,S\) be the refined shape,
whose blocks are numbered by pairs \((i, k')\) with \(k'\) a block of \(S_i\)
(`flattenBlockEquiv`). Let \(u\) be a permutation of the coordinates \(\{0, \dots, r-1\}\).

For a block \(k\) of \(C\):

- its *coarse label* `flattenCoarseLabel B S k` is the block \(i\) of \(B\) containing it;
- its *target label* `flattenTargetLabel B S u k` is the block of \(B\) containing \(u(x)\), where
  \(x\) is the first coordinate of \(k\).

Given a label \(\mathrm{cls}(k)\) in a type \(X\) for every block \(k\) of \(C\), the *flow matrix*
`blockFlowMatrix B S u cls` is the square matrix indexed by the blocks of \(B\) whose
\((i, j)\) entry is the multiset
\[
  P_{ij} = \{\!\{\, \mathrm{cls}(k) : k \text{ has coarse label } i \text{ and target label } j
  \,\}\!\}.
\]
These matrices give the support matrices of the coordinate form of the geometric lemma (Zelevinsky,
*Induced representations of reductive p-adic groups. II*, Ann. Sci. École Norm. Sup. 13 (1980),
§1.6). There \(\mathrm{cls}(k)\) is the class of the cuspidal factor in the block \(k\), and \(u\)
is the Weyl element of a term of the geometric lemma.

## Results

- `sum_singleton_eq_map`, `sum_map_sum_singleton`, `sum_filter_singleton_equiv`: elementary facts
  about sums of singleton multisets: such a sum is an image multiset, a function can be summed over
  it, and it can be reindexed along an equivalence that is compatible with the labels.
- `Fin.mem_iff_lt_card_of_downClosed`: a down-closed subset \(D\) of \(\{0, \dots, s-1\}\) is
  \(\{x : x < |D|\}\).
- `blockIndex_eq_flattenCoarseLabel`: the block of \(B\) containing a coordinate is the coarse
  label of the block of \(C\) containing it.
- `flattenTargetLabel_eq_blockMap`: for a second refinement \(S'\), the target label of \(k\) is
  the coarse label of the block `CuspidalSupport.blockMap C C' u k` of \(C' = B.\mathrm{flatten}\,S'\).
  That block of \(C'\) contains the image under \(u\) of the first coordinate of \(k\).
- `flattenCoarseLabel_blockMap_of_mem_blockWeyl`: if \(v\) preserves every block of \(B\), the
  block map of \(v\) preserves coarse labels.
- `sum_blockFlowMatrix_row`, `sum_blockFlowMatrix_column`: the row sum \(\sum_j P_{ij}\) is the
  multiset of labels of the blocks with coarse label \(i\), and the column sum \(\sum_i P_{ij}\)
  is the multiset of labels of the blocks with target label \(j\).
- `sum_blockFlowMatrix_row_filter`: for a set of columns given by a predicate \(p\),
  \(\sum_{j : p(j)} P_{ij}\) is the multiset of labels of the blocks with coarse label \(i\) whose
  target label satisfies \(p\).
- `sum_filter_flattenCoarseLabel`, `sum_filter_flattenCoarseLabel_eq_map`: a sum over the blocks of
  \(C\) with coarse label \(i\) is a sum over the blocks \(k'\) of \(S_i\), through
  \(k' \mapsto (i, k')\).
- `blockIndex_apply_index_le_iff`: suppose \(u\) is increasing on the block \(i\) of \(B\) and maps
  every block of \(C\) into a block of \(B\). Let \(b\) be the total size of the blocks with
  coarse label \(i\) and target label at most \(j_0\). Then a coordinate \(x\) of the block \(i\)
  (counted inside the block) is sent by \(u\) into a block of \(B\) at most \(j_0\) if and only if
  \(x < b\).
- `flattenTargetLabel_flattenBlockEquiv`, `flattenTargetLabel_le_iff`: the target label of the
  block \((i, k')\) is the block of \(B\) containing \(u\) applied to the first coordinate of
  \(k'\). Under the hypotheses above, the block \(k'\) of \(S_i\) has target label at most \(j_0\)
  if and only if its first coordinate is less than \(b\). So these blocks are exactly the blocks of
  \(S_i\) that lie in the first \(b\) coordinates of the block \(i\).
- `mem_blockWeyl_of_blockFlowMatrix_diagonal`: if \(u\) maps every block of \(C\) into a block of
  \(B\) and every off-diagonal entry of the flow matrix is zero, then \(u\) preserves every block
  of \(B\).

## Proofs

The row and column sums regroup a sum over the blocks of \(C\) by target or coarse label
(`Finset.sum_fiberwise`, `Finset.sum_fiberwise_of_maps_to`). Sums over blocks of coarse label
\(i\) are computed by transporting along `flattenBlockEquiv` and splitting the sum over pairs
(`Fintype.sum_sigma`).

For `blockIndex_apply_index_le_iff`, let \(f(x)\) be the block of \(B\) containing \(u\) applied to the
coordinate \(x\) of the block \(i\). Since \(u\) is increasing on the block and block indices are
monotone (`blockIndex_monotone`), \(f\) is monotone. It is constant on every block of \(S_i\),
because \(u\) maps the blocks of \(C\) into blocks of \(B\). The set \(D = \{x : f(x) \le j_0\}\) is
therefore down-closed and a union of blocks of \(S_i\). Its cardinality, computed block by block
through the coordinate numbering of \(S_i\), is \(b\). The down-set lemma identifies \(D\) with
\(\{x : x < b\}\).

For `mem_blockWeyl_of_blockFlowMatrix_diagonal`: if \(u(a)\) and \(a\) lie in different blocks of
\(B\), the label of the block of \(C\) containing \(a\) lies in an off-diagonal entry.
