# Descent of the untwisted identity to row images

`coTemperedRows` proves `CoTemperedRowsStatement` conditionally on
`EqualExponentStatement`. The fine isomorphisms have the specified
Whittaker normalization in the sorted order.

1. Read the flattened tempered blocks in the order $r$. The refined
   permutation $\tau$ preserves the real exponents. Its conjugate
   $w=r^{-1}\tau r$ preserves the sorted exponents. If $i<j$ and
   $w(j)<w(i)$, antitonicity gives both inequalities between the
   exponents at $i,j$ by applying it first at $i,j$ and then at
   $w(j),w(i)$. The imaginary parts vanish. `sorted_identity` applies
   the equal-exponent hypothesis, obtaining the rank isomorphisms from
   the reordered block maps and the identification of their source.
2. `permuted_columns` transports the actual row images and projections
   to the primed data. It uses `fromPermutedRows_heq` to compare
   induction in stages in the two indexings. The regularity and
   temperedness assumptions transport along the same equalities.
3. `middleRectangle` with the two orders both given by $r$ supplies
   the operators and the identity $d'A'U=RdA$, written here after
   transporting the target column. The maps $d,d'$ are induced row
   quotients and $A,A'$ are the reorderings. `rightRectangle` gives
   unique descent to the rows and the equality
   $\Phi d'A'=dA\Phi_2$ for the induced block maps on the quotient and
   in the sorted order.
4. `descend` uses $\Phi_2U=1$ from step 1 to obtain
   $\Phi R dA=dA$. Surjectivity of $dA$ follows from
   `langlandsProjectionOrderedRows`. This gives the desired identity
   on all vectors. `IsNormalizedTo.unique` makes it independent of the
   normalized value in the named target.

Only the values supplied by the middle rectangle are used. This argument
does not require regularity of the fine permutation on the unsorted list.
