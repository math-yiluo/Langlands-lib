# From rational class restriction to the measured identities

`PacketTable.Transfers.orderedRestriction` proves
[`OrderedRestrictionStatement`](OrderedRestriction.md). For each Levi
parameter it keeps the three measured rows and their extensions supplied
by `OrderedCuts.Restriction`. If the chosen ambient parameter is \(\delta\)
and the comparison scalar is \(c\), it uses `Finsupp.single δ (c : ℂ)`
for both identities in [`MeasuredDescent`](OrderedDescent.md).

`SameOrbit.eval_eq` applies compatibility of a value function to the
given change of representative, obtaining \(d(B)v(A)=d(A)v(B)\).
Since the discriminant multipliers agree and are positive, cancellation
gives \(v(A)=v(B)\).

## Source

`RestrictionFactors.coeff_eq` applies
[`LeviBifactorStatement`](../SimultaneousTransfer/LeviBifactor.md) to the
graph \(e(i)=j\) of the source bijection. The root and pairing comparisons
hold there by `RestrictionFactors`. Given an index \(i\), its existence
triggers the base normalization at some \(i_0\). The absolute comparison
propagates that normalization to \(i\), giving \(\ell(i)=c\,g(e(i))\)
for the Levi and ambient coefficients. Reindexing by \(e\) and applying
`SameOrbit.eval_eq` to the extended values now gives the source identity.
If the source list is empty, both sums vanish and the argument never
selects a base point.

## Ordered target

For a pair \((i,j)\), write \((k,l)=t(i,j)\) under the joint bijection.
Apply `SameOrbit.eval_eq` separately to the two compatible value functions.
The assumed comparison of coefficient products then gives
\[
  x_i y_j = c\,(z_k w_l),
\]
where \(x,y\) are the two extended row summands and \(z,w\) are the
ambient summands at \(\delta\). The lemma `joint_sum` expands each product
of sums into a sum over pairs and reindexes by \(t\). Thus a single
factor \(c\) multiplies the ambient product, even when \(t\) does not
split into separate bijections.
