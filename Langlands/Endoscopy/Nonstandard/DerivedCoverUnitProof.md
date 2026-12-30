# Transfer for derived covers with a bound on the ambient rank

`Triple.ranks_of_derivedCover` proves the numerical step of
[DerivedCoverUnit](DerivedCoverUnit.md). Work over \(K\). Base change
preserves the isogeny \(\pi:A\to D\) and the closed immersion
\(i\circ d:D\to H\). By `splitRank_le_of_isFinite` and
`splitRank_le_of_isClosedSubgroup` we have
\[
  \operatorname{rk}_{K} A \leq \operatorname{rk}_{K} D
      \leq \operatorname{rk}_{K} H \leq n.
\]
For the first inequality the target \(D\) is affine because the covering
hypothesis makes it semisimple.

The pinned torus of \(A\) is a split subtorus over \(K\). The lemma
`IsSplitSubtorus.splitTorusRank_le_splitRank` bounds the dimension of its
rational character space by the first split rank above. Scalar extension
from \(\mathbb Z\) to \(\mathbb Q\) preserves the rank of this lattice.
The linear equivalence `T.j.pull` from the rational characters of \(B\)
to those of \(A\) gives the same integral rank bound for \(B\).

`derivedCoverUnit` takes the bound \(N\) furnished at \(n\) by the
hypothesis `NonstandardUnitStatement` and supplies these two inequalities.
The prime and scale conditions, models, Haar normalizations, tests and
the conclusion `LeviTriple.Matches` pass through unchanged.
