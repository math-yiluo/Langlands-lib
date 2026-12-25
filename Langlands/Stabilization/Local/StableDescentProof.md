# Reindexing and cancellation in stable descent

The proof of `stableDescent` follows Mœglin–Waldspurger, vol. 2, VIII.2.3,
p. 959 and the argument in vol. 1, II.1.14(ii), pp. 234–238. It uses the
input data specified in [StableDescent](StableDescent.md).

First `expand` adds the proper weighted terms back to the recursive
subtraction. Including the identity term makes the sum equal to the
ordinary base map. `regroup` partitions a finite vector-valued sum by a
map of indices, deletes terms of weight zero, and evaluates each remaining
constant sum by its cardinality. The assumed coefficient relation then
gives the new weights.

In `double_sum`, apply this calculation to transfer followed by stable
descent. The identified Levi receives two classes. At the identity they
agree. At a proper term their stable projections agree, so `descends_iff`
identifies their images. Now the right sum groups by ordinary Levis, and
`expand` evaluates its inner transfer sum. This proves the double sum is
the ordinary descent sum with coefficients $d$.

Finally induct on the dimension of the source group. The ordinary descent
hypothesis evaluates the double sum as the constant term of the base.
Separate the identity parameter and use the induction hypothesis on each
proper term. Those terms cancel exactly the terms subtracted in the
source recursion, leaving the identity term with coefficients $e$.
