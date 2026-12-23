# Degree bounds for the negative Jacquet word

`InitialTowerStatement` is an auxiliary consequence of the support of
Jacquet modules for the reconstruction in AGIKMS, Lemma 7.2.2(2), printed
pp. 122–124 and §7.3. It explains why one can replace the full unitary
operator in `InitialPacking.Models` by an operator on a bounded packet
table. The truncation is part of the formalization.

`InitialTower.System` uses `TableJacquetData.Tower` and the standard degree
of the classical index. The allowed indices for each class are constant
on a family of fixed degree parity. The full induction $A_b$ on those
inputs must send each constituent along a Levi in the reverse direction
to the Jacquet functor, with general linear rank $r_b$. Consequently its
increment in `InitialCut.Data` is $2r_b$.

Let $N$ be the operators counted by `TableJacquetData.Actual` and assume
`InitialCut.Laws` for this data, as supplied by `InitialCutStatement`.
The conclusions of `Comparison` are as follows.

* A nonzero coefficient from $q$ to $p$ of `ascentJacquet N b k y` gives
  a route of $k+y$ Levis, a drop in standard degree of $2(k+y)r_b$ and
  equivalence of eligibility at the two ends.
* Suppose the starting group is eligible and in range. Assume `StandardLevi`,
  the condition that passing to the classical factor of a standard parabolic
  preserves the family and drops standard degree by a nonnegative even
  number. Full ordered models at the above coefficient then give ordered
  models with the restricted unitary induction. No additional bound on the
  final unitary power is required.
* An Aubert permutation fixing the group of each label and commuting with
  full induction commutes with the restricted induction.
* On a bounded table the family spectrum of any selected occurrence has
  only eligible labels within the bound.

These conclusions do not construct the full operators or the intertwining
maps in the ordered models.
