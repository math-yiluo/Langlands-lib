# Inversion sets of length-additive products of permutations

`permutationOnPairs` applies a permutation to both entries of a pair.
If the inversion counts of \(u\) and \(v\) add to that of \(uv\), then
`permutationInversions_mul_of_length_additive` identifies the inversions
of \(uv\) with the disjoint union of the inversions of \(v\) and the
inversions of \(u\) transported by \(v^{-1}\).

To prove it, pull each inversion of \(u\) back along \(v^{-1}\).
An ordered pullback gains an inversion in the product. A reversed
pullback, put back in increasing order, cancels an inversion of \(v\).
The two cases partition the inversions of \(u\). Counting the retained
and gained inversions shows that the length equality forces the
cancellation set to be empty. Products of scalar factors over inversions
then factor by `prod_permutationInversions_mul_of_length_additive`.

This is the type A inversion-set identity used in the length-additive
intertwiner composition of Kazhdan–Patterson, *Metaplectic forms*,
§I.2, Proposition I.2.3(a), pp. 63–64 (PDF pp. 30–31), and the passage to
normalized operators in Theorem I.2.6, p. 67 (PDF p. 34).
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
