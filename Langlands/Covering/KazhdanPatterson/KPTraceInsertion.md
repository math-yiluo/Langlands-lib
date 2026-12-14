# Local lifts by insertion of a matching pair

Suppose the covering weights $b_j$ sum to a nonzero linear weight $a$. The predicate `kpTraceInsertion a b x y` means that the modified weights $b_j y_j$ sum to $a x$ and the values $y_j$ are constant on the support of $b$. For any $j$ in that support, multiplying the original sum by $y_j$ gives the same summands. Uniqueness of sums and cancellation of $a$ prove `kpTraceInsertion.eq`, namely $y_j=x$.

`KPTraceCoverData.localLift_of_insertions` applies this observation at a finite place. Given a splitting and Haar measures on the linear centre and covering group, it chooses measures on the linear group and covering centre using `kpCharacterLiftOfTrace`. The finite place pairing is the inverse norm-residue pairing, and the diagonal formula follows from `kpFinitePlaceLocalCocycle_diagonal` and the twisted cocycle identity.

For a family of genuine discrete summands with a finite invariant quotient measure, assume the insertion property for all centrally matching pairs with the covering test supported on the regular determinant-power locus. The inserted covering values are the local isotypic characters. The inserted linear value is the character of an irreducible admissible model times $|n|_v^{r+1}$ and the inverse of `kpCharacterLiftConstant` in rank $r+1$. The matching character must have open kernel.

The result supplies an actual local model and `IsKPFinitePlaceLocalLift` for every nonzero term. The proof uses `exists_finiteTraceModel` and genuineness of the model, rewrites the isotypic character by `kpIsotypicCharacter_eq`, and applies the normalized trace criterion to the cancelled identity. Neither the inserted sums nor constancy on the support are derived from agreement of Satake parameters here.
