# Holomorphy by induction on the inversion count

`normalized_holomorphic_of_adjacent` takes a predicate on the individual
blocks and a predicate \(C\) on real parameter gaps. Given irreducible
admissible blocks satisfying the block predicate, it deduces holomorphy
where \(C(\operatorname{Re}(s_i-s_j))\) holds for every inversion \((i,j)\).
It assumes holomorphy for an adjacent swap when its exchanged pair satisfies
the gap condition, together with the normalized cocycle and the existence of
unnormalized presentations and pair factors.

The identity permutation has an everywhere regular presentation by
`exists_identity_presentation`. For a nonidentity \(\sigma\), take an
adjacent descent \((i,j)\) and let \(\tau\) exchange \(i\) and \(j\).
In \(\sigma=(\sigma\tau)\tau\), the second factor has sole inversion \((i,j)\).
The length-additive inversion formula places the pullback of each inversion
of \(\sigma\tau\) by \(\tau\) in the inversions of \(\sigma\), so the gap
condition persists at the permuted parameter. Induction on the smaller
inversion count gives regularity for \(\sigma\tau\), and
`exists_normalized_compose` gives a presentation regular at \(s\) for
\(\sigma\).

This is the permutation argument used by the reductions of
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.1 (2) and (3),
with nonnegative and zero real gaps respectively.

The singleton inversion formula uses `GeneralLinear.permutationInversions_adjacentSwap`.
