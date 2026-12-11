# Images and reversals of word interleavings

`IsWordInterleaving words w` (in `Langlands.Combinatorics.IncreasingWordsInterleaving`)
says that the list `w` is obtained by interleaving the nonempty words of the list
`words`, taking the letters of each word in their order. This module records how the
relation behaves under letter maps and under reversal.

## Results

- `IsWordInterleaving.map g`: applying a map `g : α → β` to every letter of the
  words and of `w` preserves the relation.
- `IsWordInterleaving.of_map hg`: conversely, for injective `g`, an interleaving of
  the images comes from an interleaving of the original words. When `w` is
  nonempty, `α` is inhabited and `Function.invFun g` is a left inverse of `g`;
  applying `map` with this left inverse returns the original words and `w`. When
  `w` is empty, the image words are empty, so `words` is empty.
- `IsWordInterleaving.snoc`: appending a letter `a` to the end of one source word
  appends `a` to the end of an interleaving. The source word may be empty, and the
  word lists are compared up to permutation.
- `IsWordInterleaving.reverse`: reversing every source word and the interleaved
  word preserves the relation. The induction on the interleaving moves the first
  letter of `w` to the end by `snoc`.
- `IsWordInterleaving.of_reverse`: the converse, obtained by applying `reverse`
  twice.

These facts are elementary list combinatorics. They are used to transport the
interleavings produced by Jacquet module computations through smooth duality: the
dual of a segment has the reversed word of dual weak classes. Duality on weak
classes is injective, so `of_map` removes it.
