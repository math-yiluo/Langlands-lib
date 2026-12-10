# Flat sections under Jacquet regrouping

`leviJacquetRegrouping_flat_heq` compares two ways to flatten a section of the
nested normalized product \((AB)C\). One applies `leftNestedToFlatCanonical`
directly. The other applies `leviJacquetRegrouping` to obtain a section of
\(A(BC)\) and then applies `rightNestedToFlatCanonical`. Both yield the same
ordered three-factor section under entry-preserving transport along
\((a+1+b+1)+(c+1)=(a+1)+((b+1)+(c+1))\).
`threeBlockFlatRankReassociation` is the normalized product equivalence
along this rank equality for the ordered three-factor family.

The proof uses the defining composition in `JacquetThreeBlockRegrouping`.
The inverse right flattening in that composition cancels with the final
right flattening. For the remaining inverse rank transport, eliminating the
rank equality identifies both smooth functions by pointwise equality on
matrices. Heterogeneous equality retains the two section carriers indexed
by their respective parenthesizations. The canonical version specializes
this calculation to the smooth bundles of the three inducing representations.
