# Cancellation of the compact Jacquet chamber tests over coarsenings

Fix a fine shape of positive rank, positive weights on its blocks, and slopes with weighted sum zero. A coarsening contributes its sign `(-1)` to the power of the number of retained cuts when the ordinary descending tests at removed cuts and the positive prefix tests at retained cuts all hold. The sum of these signed indicators is one for the one-block shape and zero for every proper fine shape.

The proof uses `BlockShape.cutEquiv` to identify a coarsening with a subset of the fine coordinate cuts and `BlockShape.cutBlockEquiv` to label that subset by adjacent block pairs. This preserves the number of retained cuts. Products of the individual zero-one tests give each coarsening indicator. After this reindexing, `compactJacquetChamberSum_eq` supplies the cancellation.
