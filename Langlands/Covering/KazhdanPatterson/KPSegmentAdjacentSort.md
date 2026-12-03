# Adjacent sorting of segment words

A permutation other than the ascending word has an adjacent descent. Exchanging
the two entries of a descent strictly increases the sum of each entry times its
position. Among the occurring words other than the ascending word, one can
therefore take a word of maximal sum. If occurring words are closed under
correcting a descent, correcting that word must give the ascending word. It
follows that excluding the adjacent transpositions of the ascending word
excludes every other word.

The descending criterion follows by reversing the labels. In the Jacquet
calculation these criteria apply once one has controlled a pair of adjacent
target positions by restriction in stages.

For a fixed merge, labels outside the merged slots determine the
unordered pair left in those slots. The two possible words differ
by the adjacent transposition. A single natural-number weight stores
the singleton labels as digits with base one greater than the word
length, using zero digits in the two merged positions. Uniqueness
of these digits recovers the singleton labels.
