# Joint local sections from a separation of finite slices

`jointLocalSections_of_separation` proves
[`JointLocalSectionsStatement`](CuspidalPairEisensteinJointSections.md)
with the same block models and base-point conditions as `jointLocalSections`,
but for arbitrary finite slices $A_0,A_1$ satisfying the span condition.
It takes an equivalence from the tensor product of the selected local pair
spaces with a complementary space $W$ to the tensor product of the two
slices. At each compact point trivial on $S$ it requires a finite sum
expansion of the normalized slice in these coordinates, with Shahidi
source evaluations and coefficients in $W$.

The proof uses this expansion in step 3 of the joint local sections
argument. In the setting of `jointLocalSections` the slices are those of
the given presentations and `separationEquiv` supplies the equivalence.
In [`jointLocalSections_full`](../GeneralLinearResidualFullSections.md)
the slices are the full finite restrictions and the complement includes
the two archimedean multiplicity spaces.
