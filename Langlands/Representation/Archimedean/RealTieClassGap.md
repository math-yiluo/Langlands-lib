# Inserting a gap in the weights of a Levi tie partition

`RealTieClassGap.realTieClassGap` inserts any number of empty classes immediately before a specified class of a real Levi tie partition. The flattened list of blocks and the tie conditions are preserved. The index of a position's class is unchanged before the chosen class begins and increases by the number of empty classes from that position onward. This changes the weights of a positive diagonal scaling without changing the nonempty Levi blocks of the standard list.

The construction inserts a list of empty lists between the prefix and suffix of the original list of classes. The original classes appear at their original indices or at indices shifted by the gap length. The first positions of those classes are preserved because the inserted ranks are zero. The `pos` and `cls` formulas then give the asserted change in the scaling indices at every position.
