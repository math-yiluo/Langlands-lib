# From orbit counts to the labels of the flag sum

This module separates the numerical and geometric inputs to the use of
Lemma 10.2 in J. Arthur, *A stable trace formula I. General expansions*,
§10, pp. 139–140. The comparison uses a pair of Levi data, the extension
orbit of the overgroup, and the inner form on the product side.

`StableLevel.orders` reads the two Weyl orders of an occurrence. In the
full group these orders agree and the ratio is one by positivity of the
ambient order. In a proper Levi the numerator is its own Weyl order.
`StableLevel.weight_eq` separates this ratio from the endoscopic weight
of the elliptic summand. A distinguished summand has endoscopic weight
one, so only the Weyl ratio remains. Applying this to both kinds of flags
gives `flagWeight_eq`. The group coefficient is the auxiliary weight
for a proper overgroup and one for the original group.

`LeviPairOrbit.Scalars` identifies the three individual rational
coefficients with the expressions in terms of the kernel ratio, centre
orders and outer groups. `OrdinaryLeviWeights.scalars` obtains them in
the universe of number fields of `OrdinaryLeviWeightsStatement` by
applying its first assertion to the global data of the two groups.

`FibreCounts` requires the following numerical identifications for each
orbit of extensions.

* For a common multiplicity $n$, the number of flags is $n$ times the
  product of the outer orbit size and the Levi orbit size in the overgroup.
  The product count is $n$ times the product of the inner Levi orbit size
  and the ambient relative orbit size.
* The Weyl orders agree with those of the respective actions, the
  individual group and Levi weights agree with the specified scalars,
  and the extension weight includes the size of its orbit.

`FibreCounts.labels` gives the bijections by comparing cardinalities
with $n$ copies of the orbit products. The designated representatives
make both fibres nonempty, so their positive cardinalities yield finite
enumerations on the other side as well. The two weight formulas and
rational casts give the required weights. These bijections are only used
for counting. The construction assumes the numerical identifications
and the relative Weyl group isomorphism. It does not prove the orbit
sizes for a particular group.
