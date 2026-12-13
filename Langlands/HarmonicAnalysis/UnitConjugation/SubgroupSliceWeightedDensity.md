# Weighted density estimates from a subgroup slice

`SubgroupSliceWeightedDensity` transfers compact weighted bounds on a
centralizer slice to local essential bounds in the ambient semisimple
slice coordinates. Assume the ambient distribution has a measurable
locally integrable density and its pullback by the test pushforward on
$Γ × U$ is subgroup Haar tensored with a distribution on $U$. The latter,
extended by zero, must have a locally integrable density with compact
bounds for its norm times the centralizer adjoint weight. Then every point
in the image of the subgroup slice map has an open neighborhood on which
the ambient density times the ambient weight is essentially bounded in norm.

The proof adapts `sliceWeightedDensity` to the product with the subgroup.
The tensor integral and `volumeDensityComparison` identify the pulled-back
density almost everywhere. Regular slice points form a conull set. At these
points the ambient weight is the centralizer weight times a continuous
determinant factor, by `adjointEtaWeight_slice` and conjugation invariance.
Bound both contributions on the projection of a compact open neighborhood
in the product. `exists_open_ae_of_testPushforward` transfers this estimate
to the ambient space.
