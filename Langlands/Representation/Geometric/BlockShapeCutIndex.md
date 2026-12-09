# Indexing coordinate cuts by consecutive blocks

`BlockShape.cutBlockEquiv` identifies the positions between adjacent blocks with the interior coordinate cuts of a block shape. It sends a position to the last coordinate of the block on its left. The first coordinate of the next block is exactly one larger by the enumeration in `Langlands.Group.GL.Blocks`. Distinct block positions give distinct cuts, and `BlockShape.cuts_card` proves surjectivity.

`blockIndex_le_cutLeftBlock_iff` identifies a prefix in the block numbering with the interval up to the corresponding cut in the coordinate numbering. `flatten_cutCoordinate_mem_iff` characterizes the fine cuts retained in the coarse shape. A fine cut is retained precisely when its two adjacent fine blocks have different coarse labels. The proof compares the labels of its two adjacent coordinates under the flattening map.
