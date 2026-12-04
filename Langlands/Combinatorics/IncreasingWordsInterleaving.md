# Extremal interleavings of increasing words

This module compares interleavings (shuffles) of finite families of words. It
uses no representation theory. All declarations are in the namespace
`Langlands.Combinatorics`.

## Interleavings

`IsWordInterleaving words w` is an inductive predicate on a list `words` of
words and a word `w`. The empty family interleaves to the empty word. If `words`
is a permutation of `(a :: v) :: rest`, then `a :: w` is an interleaving of
`words` whenever `w` is an interleaving of the family obtained by replacing
`a :: v` with `v`, or deleting it when `v` is empty. Thus each step reads the
first letter of one nonempty word, and the letters of each word are read in
order. The order of the family is irrelevant.

* `IsWordInterleaving.of_flatten`: if no word of `l` is empty, then
  `l.flatten` is an interleaving of `l`.
* `IsWordInterleaving.of_perm`: interleavings of `l` are interleavings of every
  permutation of `l`.
* `wordAtTag tag letters` is the subsequence of letters of a tagged list
  `letters : List (β × α)` whose tag is `tag`.
  `IsWordInterleaving.of_tagged` assumes that the tag list `tags` has no
  duplicates and contains every tag that occurs. Under this assumption the
  untagged list `letters.map Prod.snd` interleaves the nonempty words
  `wordAtTag tag letters`, `tag ∈ tags`.

## The greatest interleaving

For the rest of the module `α` is linearly ordered and lists carry the
lexicographic order.

`IsWordInterleaving.le_flatten_of_sorted` assumes that `w` interleaves `words`,
that `l` is a permutation of `words` sorted in weakly decreasing lexicographic
order, and that every word of `l` is nonempty and strictly increasing. It
concludes `w ≤ l.flatten`.

The proof is induction on the interleaving. Let `a` be the first letter read,
from a word `a :: v`, and let `b :: t` be the first word of `l`. Since `l` is
sorted, `a ≤ b`. If `a < b`, the comparison is decided at the first letter.
Otherwise `a = b`. Reading `a` leaves the tail `v`, which may be empty; the
remaining family contains `v` only if `v` is nonempty.

* If `a :: v` equals the first word, the remaining family is a permutation of
  `ls` when `v` is empty and of `v :: ls` otherwise. Both are sorted, with
  nonempty strictly increasing words, so induction bounds the rest of `w` by
  `v ++ ls.flatten`.
* Otherwise `a :: v < a :: t`, so `v < t` lexicographically. Every letter of `v`
  exceeds `a`, while every other remaining word begins with a letter at most
  `a`. Sort the other remaining words in weakly decreasing order and prepend `v`
  if it is nonempty. The result is again sorted and satisfies the hypotheses,
  and induction bounds the rest of `w` by `v` followed by the concatenation of
  the sorted words. That word is strictly below `t ++ ls.flatten`: the
  comparison of `v` with `t` survives appending, because the heads of the other
  words are at most `a`, below every letter of `t`. When `v` is empty, `t` is
  nonempty and the same argument applies.

## Recovering the words

`splitBy_lt_flatten_of_sorted` shows that cutting `l.flatten` into its maximal
strictly increasing runs (`List.splitBy` with `<`) returns `l`. Its hypotheses
are those of the previous theorem: `l` is sorted in decreasing lexicographic
order and its words are nonempty and strictly increasing. Inside a word
consecutive letters increase. Between consecutive words the first letter of the
later word is at most the first letter of the earlier word, hence at most its
last letter.

`eq_of_mutual_interleavings`: let `l` and `l'` both satisfy these hypotheses.
If `l'.flatten` interleaves `l` and `l.flatten` interleaves `l'`, then
`l = l'`. The greatest-interleaving bound in both directions gives
`l.flatten = l'.flatten`, and the run decomposition recovers the lists.

## Intended application

Fix the setting of Mínguez and Sécherre, §§4.2–4.3 and §5.5: a connected banal
support `s` with `supp(s) = [ρ] + [ρμ_ρ] + ... + [ρμ_ρ^t]` for an irreducible
cuspidal `ρ` and `0 ≤ t ≤ e(ρ) - 1`. Segments are `[a, b]_ρ` with
`0 ≤ a, b ≤ t`. Definition 4.3 orders them by `a`, then by `b`, and the ordered
form of a multisegment `m` of support `s` is its enumeration
`Δ_1 ≥ Δ_2 ≥ ... ≥ Δ_r` (§4.3). Write `[a, b]_ρ` as the increasing exponent word
`a, a + 1, ..., b`. A smaller `a` gives a smaller first letter, and at equal
`a` a smaller `b` gives a proper prefix. So Definition 4.3 is the lexicographic
order of the words, and an ordered form is a family sorted as in
`le_flatten_of_sorted`.

The letter `j` stands for the cuspidal representation `ρμ_ρ^j`; since
`t < e(ρ)`, distinct letters of the window give non-isomorphic representations.
Here `μ_ρ` is `ν_ρ` when `⟨Δ⟩` denotes `Z(Δ)` and `ν_ρ^{-1}` when `⟨[a, b]_ρ⟩`
denotes `L([-b, -a]_ρ)` (§5.1). The choice is uniform over the segments (Remark 5.3).
By Proposition 5.1(3), the full cuspidal Jacquet module of `⟨[a, b]_ρ⟩` is
`ρμ_ρ^a ⊗ ... ⊗ ρμ_ρ^b`, the increasing word of the segment. With the `ν_ρ`
convention the word of `L([a, b]_ρ)` is decreasing (Proposition 4.10(2)), so the
uniform choice of `μ_ρ` is what makes all words increasing. By the geometric
lemma, each irreducible constituent of the full cuspidal Jacquet module of a
product `⟨Δ'_1⟩ × ... × ⟨Δ'_r'⟩` is the tensor product of the letters of an
interleaving of the words of the `Δ'_i`.

In §5.5 the word (5.9), the concatenation of the words of the ordered form of
`m`, occurs in the Jacquet module of `⟨m⟩`. For `m' < m` of the same support it
does not occur in the Jacquet module of `⟨Δ'_1⟩ × ... × ⟨Δ'_r'⟩`. This module
supplies the combinatorial bound used there: every interleaving of the words of
`m'` is at most their concatenation in the ordered form. The comparison of that
concatenation with the word (5.9), and all representation-theoretic inputs
(Proposition 5.1, the geometric lemma, exactness of the Jacquet functor), are
not part of this module.
A. Mínguez and V. Sécherre, *Représentations banales de `GL_m(D)`*, Compositio
Math. 149 (2013), Definition 4.3 and §§4.2–4.3, printed p. 686; Proposition
4.10(2), printed p. 688; §5.1, Proposition 5.1 and Remark 5.3, printed p. 689;
§5.5 and (5.9), printed p. 692.
[doi:10.1112/S0010437X12000590](https://doi.org/10.1112/S0010437X12000590)
