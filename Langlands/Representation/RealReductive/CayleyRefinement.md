# Refining a transformed sum through a zero Levi

`HasFineInductionSum` records an orthogonal sum of exactly $n$ irreducible
normalized inductions of fine basic data with imaginary exponents. The
original induction must be unitary. Each coefficient representation has
the same universe as the original coefficient. The length matters for the
commutant estimate in `hasFineInductionSum_of_zeroLeviParabolic`.

A `HasCayleyDecomposition` gives such a sum for some $n$. For each limit
coefficient, use the nondegeneracy from basic data and the constituent
carrying the singular coroot witnesses. A lattice obstruction rules out a
realized reflection without any density assumption on the ambient group.
On full real points in the sense of `IsConnectedRealPoints` the converse
follows from `hasCayleyDecomposition_of_fine`, using the lattice criterion
of `FineLimitSingularCorootData`.

## Proof of the refinement theorem

Let $S$ be the original pair, $P$ the outer pair, and $T$ the parabolic of
the zero Levi of $P$ obtained by projecting $S$. The split part of $P$ is
contained in that of $S$, and the regular element of $P$ belongs to the
closed positive chamber of $S$. Assume inner type, a unitary irreducible
coefficient, and an imaginary exponent for $S$.

Suppose the inner induction for $T$ has a fine induction sum of length
$n$. Induce its pieces through $P$ using the restriction of the original
exponent. There are two sufficient conditions for the resulting pieces to
form an orthogonal sum of irreducibles.

* If the Levi of $P$ is the full group, the inner pieces inherit unitarity
  from their equivariant isometries. Each remains irreducible by
  `isIrreducible_normalizedInduction_of_fullLevi`. Apply
  `normalizedInduction_orthogonalSum` and transport the embeddings and
  surjectivity through `exists_zeroLeviParabolicInductionEquivalence`.
* If the commutant dimension of the original induction is at most $n$,
  apply `zeroLeviParabolicInduction_isOrthogonalSumOf_of_commutant_bound`.
  The commutant is finite dimensional by the imaginary induction theorem
  `finiteDimensional_commutant_normalizedInduction`.

Each inner piece is itself induced from a pair $Q$. Replace the iterated
induction by the induction of the refinement of $P$ by $Q$ using
`refinementEquivalence`. The zero Levi identification transports fine
basic data by `isFineBasicData_toUnitsEquiv`. The exponent evaluates on
the two split coordinates as the sum of the exponents, hence is imaginary.
This proves the length-preserving assertion.

For `hasCayleyDecomposition_of_centralSplitDecomposition`, the outer split
part is the split center. All restricted roots vanish on it, so the chamber
condition holds and the outer Levi is full. Any transformed decomposition
of the inner induction now suffices. This argument places no connectedness
or density hypothesis on the intermediate zero Levi.
