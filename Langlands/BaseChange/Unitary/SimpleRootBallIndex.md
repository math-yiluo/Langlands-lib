# Reduction indices on root subgroups

The indices underlying the volume calculation of W. Casselman, *The unramified principal series of p-adic groups I. The spherical function*, Compositio Math. 40 (1980), §1, p. 390, (12)–(15), can be computed here by reduction. For a root subgroup functor $U$ on a nonzero character ray, the index of the first congruence subgroup in its integral points is $q^{\dim\operatorname{Lie} U}$, with the dimension taken on the generic fibre.

1. Over a finite field the torus action on the tangent space of the root subgroup has no zero weight, by its positive weight description. For the smooth connected affine representative, the torus action criteria give unipotence and a split series. Its length is the Lie dimension, and each step contributes the cardinality of the field to the product in `root_card`.
2. For a smooth integral model embedded as a closed subgroup, reduction of the embedding is injective on points. Thus the ambient congruence condition pulls back to the subgroup's own congruence condition. Henselian lifting gives the full special fibre point count as the index in `closed_index`.
3. `root_index` applies these facts to the smooth closed integral root model with geometrically connected fibres. Base change identifies its special fibre with the residue root subgroup. Constancy of Lie dimension and the generic representing map give the asserted tangent dimension.

`index_ray` transports the computation to the split torus of the root data. `index_radical` then uses the equality of the image of the base root group with the intertwining radical.
