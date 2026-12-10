# The cut indices of a Jacquet table

`CyclicJacquetTableCutIndicesStatement` identifies the positions of a positive table entry in the source and target refinements. Both blocks have rank equal to the entry. The source cut starts at the sum of the preceding entries in its column. The target grouping sends the position of the entry to this source cut. These are the indices of the Steinberg cuts in Waldspurger 1991, III.5.

The equivalence `genShapeIndex` reads the positive entries in order. It bijects the indices preceding a cut with the positive entries preceding the corresponding table position. Summing their sizes gives the prefix formula because the omitted entries are zero. The source and target cell labels agree under this correspondence, so `cellBlockEquiv` matches the two positions.
