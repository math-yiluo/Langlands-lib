# Common pullbacks for stable blocks at two levels

The rearrangement of elliptic terms in Arthur, *A stable trace formula I*, §10, pp. 139–140, uses the same stable Levi labels in different auxiliary presentations. When one separates the added-place factors of §8, (8.1)–(8.2), the original test evaluation also has to be compared. This module derives a way of retaining both comparisons with a single choice of indices.

`StableBlock.Presentations` assigns an original-level presentation to each enlarged stable label. `Pullback` gives a change of the whole enlarged block and a tensor change to the specified target presentation at each index of that change. `eq_of_setting` identifies two blocks in the same resolved system by their settings, using uniqueness of the coefficient case and of the unipotent part.

## Measured construction

`EllipticTransport.TensorData` uses one global central extension for the pullbacks at both levels. It requires the invariant form comparison on admissible enlarged tests, coverage and stable tensors for the two unramified products, and membership of the pulled tests on the additional places. Given the raw families, raw lift and conjugacy measure statements, quasisplitness and a unipotent part, `TensorData.pullback` combines `measuredChange` with `measuredTensorChange`. The two use the same matching. For proper auxiliary transfers `TensorData.visible` applies `measuredChange_visible` under the ambient transport and intertwining hypotheses, including matching of transfer and basis, toral images, Weyl constancy, local variation and preservation of the indicated identity part.

## Comparing two pullbacks

`Common` holds pullbacks to the same presented block. `Common.change` composes the first enlarged change with the inverse of the second. `Common.index` cancels the second index equivalence against its inverse. Thus `pullLeft` and `pullRight` really land in the same presentation, even though the maps on tests at the added places need not be invertible.

When the two changes detect the same subset of the common block, `respects` gives preservation of visibility under the composite. `visible_all` covers two full blocks. Finally, `agree` takes original tests with the given presentations. If the difference of their two transported tests is stably null in the common presentation, the very same tensor changes witness `OriginalTest.Agree`. The stable nullity is an input to this criterion.
