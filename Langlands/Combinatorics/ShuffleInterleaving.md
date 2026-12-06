# Shuffles of concatenated words are interleavings

This module connects permutations of positions with the interleaving predicate
`IsWordInterleaving` of `Langlands.Combinatorics.IncreasingWordsInterleaving`.
It uses no representation theory. Its declarations are in the namespace
`Langlands.Combinatorics`.

## Setting

There are `k` words; word `i` has `L i` letters. A letter is addressed by a pair
`⟨i, j⟩ : Σ i : Fin k, Fin (L i)` (letter `j` of word `i`), and
`letter : (Σ i, Fin (L i)) → α` gives the letters. An equivalence
`φ : (Σ i, Fin (L i)) ≃ Fin N` numbers all letters, and a permutation
`w : Equiv.Perm (Fin N)` moves them.

## Definition

* `shuffleWord φ w letter` is the word of length `N` whose letter at position `p`
  is `letter (φ.symm (w.symm p))`. Thus the letter addressed by `⟨i, j⟩` stands at
  position `w (φ ⟨i, j⟩)`.

## Theorem

* `IsWordInterleaving.of_shuffle`: assume every word is nonempty (`0 < L i` for all
  `i`) and `w` keeps the letters of each word in their order, that is,
  `j ↦ w (φ ⟨i, j⟩)` is strictly monotone for each `i`. Then `shuffleWord φ w letter`
  is an interleaving of the list of words
  `List.ofFn fun i => List.ofFn fun j => letter ⟨i, j⟩`.

For example, with `φ` listing the pairs word by word, `shuffleWord φ w letter` is
the concatenation of the words permuted by `w`, and the theorem says that a
permutation preserving the relative order within each word produces an
interleaving.

## Proof

Each position `p` is tagged by the word `(φ.symm (w.symm p)).1` it comes from, and
`IsWordInterleaving.of_tagged` (with the tag list `List.finRange k`) shows that the
untagged word interleaves the nonempty subsequences of letters with a given tag.
It remains to identify the subsequence with tag `t` with word `t`. The positions
with tag `t`, in increasing order, are `List.finRange N` filtered by the tag; the
list `(List.finRange (L t)).map fun j => w (φ ⟨t, j⟩)` has the same elements,
without repetition, and is strictly increasing by hypothesis. Two strictly
increasing lists that are permutations of each other are equal
(`List.Perm.eq_of_pairwise`), so the subsequence with tag `t` is
`List.ofFn fun j => letter ⟨t, j⟩`. A private lemma rewrites the `filterMap`
defining `wordAtTag` as a `filter` followed by a `map`. Since every word is
nonempty, the filter removing empty words in `IsWordInterleaving.of_tagged` keeps
all `k` words.
