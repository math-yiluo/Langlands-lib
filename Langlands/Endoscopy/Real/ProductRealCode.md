# Recovering real weights and changing the starting parameter

`Discrete.eq_iff` recovers the multiset of pairs $(c,k)$ from the
standard formal sum of a discrete presentation. Here $c$ gives a line
with its sign, an orthogonal plane, or a symplectic plane, and $k$ is
the doubled weight. The two presentations may even use different shapes
and different real data. As in `ProductGlobalization`, equality here is
equality of standard classes. No orientation or ordering is recovered.

The argument derives from the matrix formulas in `ProductRealRows` and
`ProductRealForms`. In a plane the action of a norm-one complex number
$z$ is trivial precisely when $z^k=1$. Simultaneous conjugacy preserves
that test. Taking a primitive $k$th root of unity shows that the positive
weight $k$ divides any other positive weight giving the same plane.
Reversing the argument gives equality. Parity then distinguishes the two
kinds of plane. Lines have different rank, and their determinants at $j$
recover their signs.

`realBlockOf_inj` applies these tests to a pair of valid rows.
`readRow` is a partial inverse by choice. Applying it termwise reads the
multiset, and applying `realBlockOf` termwise gives the converse.
`realSum_nodup_iff` characterizes absence of repeated blocks by injectivity
of the list of pairs.

For the common auxiliary parameter of AGIKMS, Appendix E, Lemma E.3.1,
`Discrete.reweight` allows new separated weights of the required parity
on the same shape. Equal plane weights are excluded by separation. Two
identical lines would already have coincided in the old presentation.
The new sum has the same degree because every row keeps its rank.
`standardImage_realSum` supplies the standard presentation under
`DirectSumLStatement`, and `RealData.AcceptsStandard` passes to the marked
image. The result imposes no condition on the new central character.
