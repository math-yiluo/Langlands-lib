# Extremal enumerations for multisegment exhaustion

The weight `kpSegmentDegreeSquareSum l` of a list `l` of genuine cuspidal
segments is the sum of the squares of the segment degrees, counting every
occurrence. If the degrees add up to `r`, the weight is at most `r ^ 2`.

`kp_degreeSquareSum_lt_of_union` is the arithmetic behind the replacement
step. Suppose two degrees `a` and `b` are replaced by `U` and `I` with
`U + I = a + b`, and `U` exceeds both `a` and `b`. Then
`U ^ 2 + I ^ 2 - a ^ 2 - b ^ 2 = 2 (U - a) (U - b)` is positive. The case
`I = 0` is allowed, as for two juxtaposed segments, whose intersection is
empty.

## The conditional collection lemma

`KPMultisegmentOrdering.exists_ordered_of_local_replacements` has the
following hypotheses on a predicate `P` on segment lists:

* some list satisfies `P`, and every list satisfying `P` has total degree
  `r`;
* there is a real-valued key with `key a < key b` whenever `a` weakly
  precedes `b`;
* if `P (s ++ a :: b :: t)` holds and neither of `a` and `b` weakly precedes
  the other, then `P (s ++ b :: a :: t)` holds;
* if `P (s ++ a :: b :: t)` holds and `a` weakly precedes `b`, then either
  `P (s ++ b :: a :: t)` holds, or `P (s ++ w ++ t)` holds for some list `w`
  of strictly greater weight than `[a, b]`.

In each move the prefix `s` and the suffix `t` are arbitrary and stay
unchanged. Under these hypotheses some list `l` satisfying `P` has an
enumeration `KPMultisegmentOrdering.ofList l` satisfying `IsPrecedenceOrdered`:
no segment weakly precedes a later one.

The proof first takes the lists in `P` of maximal weight. Since the weight is
bounded by `r ^ 2`, this is a minimum of the natural number `r ^ 2` minus the
weight. Among these lists, it then minimizes the number of forward weak
precedence pairs, counted by `relationInversions`. Adjacent swaps permute the
degrees, so they preserve the weight. A swap of an unrelated pair also
preserves the pair count, so the extremal lists are closed under such swaps.
Now let `a` weakly precede the next segment `b` in an extremal list. By the
strict key, `b` does not weakly precede `a`. So the swapped list would have
fewer forward pairs, and a heavier replacement would exceed the maximal
weight. Both alternatives of the last hypothesis are therefore excluded, so no
member of the extremal collection has an adjacent forward pair.

The extremal collection is thus closed under unrelated adjacent swaps, and
none of its members has an adjacent forward pair. With the strict key, the
Library theorem `relationInversions_eq_zero_of_closed` then gives zero forward
pairs in the chosen list. Its proof sorts the list by decreasing key through
adjacent swaps. Each such swap exchanges an adjacent pair with increasing key,
which is unrelated in both directions: one direction by the absence of
adjacent forward pairs, the other by the key. So every intermediate list stays
in the collection with the same inversion count, and the sorted list has no
forward pair because weak precedence strictly increases the key. This
argument does not claim that an arbitrary forward pair can be made adjacent by
unrelated swaps; for instance `[0,1]ρ`, `[1,2]ρ`, `[2,3]ρ` has three forward
pairs and no unrelated adjacent pair. `isPrecedenceOrdered_iff_pairwise` turns
the vanishing count into the condition `IsPrecedenceOrdered` of the
enumeration.

The representation-theoretic rules for exchanging or replacing adjacent
segments are hypotheses of the lemma; this module does not prove them.

## Sources

Kaplan, Lapid, and Zou, Proposition 7.4 (printed p. 1083), identify the socle
and cosocle of the product of two weakly preceding segments through their union
and intersection. Their Theorem 7.5 (printed p. 1084) states the
classification with enumerations satisfying `IsPrecedenceOrdered`. For the
exhaustion part it refers to Mínguez and Sécherre and gives no details.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

Mínguez and Sécherre, Section 5.7 (printed pp. 692–694), take the families
of segments whose product contains the representation. They minimize the number
of inversions directly and use Lemma 5.12, so that a swap and a union and
intersection replacement both strictly decrease the inversion count.
[doi:10.1112/S0010437X12000590](https://doi.org/10.1112/S0010437X12000590)

The lemma here is a derived variant of that argument. It first maximizes the
squared-degree weight and only then minimizes inversions. This way the
replacement branch is controlled by the arithmetic inequality above, and no
inversion count for the union and intersection is needed.
