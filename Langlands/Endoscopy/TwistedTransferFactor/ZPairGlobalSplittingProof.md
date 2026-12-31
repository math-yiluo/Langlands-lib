# Proof of geometric splitting for ordinary global endoscopy

The theorem `zPairGlobalSplitting` proves `ZPairGlobalSplittingStatement`. It assembles the geometric ingredients of the argument of Kottwitz and Shelstad, *Foundations of twisted endoscopy*, §2.2, Lemma 2.2.A, in the matrix setting. The compatibility of the dual realization with the pinned section, lifts and centre maps is assumed as in the statement.

## A common finite quotient

Take any continuous matrix section of the ambient Galois L-group given by its dual model. Intersect its kernel with that of the specified splitting section of the target Galois L-group. For each section, `exists_openSubgroup_le_ker` applies because the absolute Galois group has arbitrarily small open subgroups and complex general linear groups have no small subgroups. Each kernel contains an open subgroup and is therefore open. The intersection is open and normal. The Galois quotient is discrete and finite by compactness, and the dense image of the Weil projection meets every coset. Composing with the quotient map gives the required continuous surjection.

On its kernel, the ambient section gives the lift with identity matrix and the prescribed target section has identity matrix. The latter fact suffices for `ZPair.centreAction` to descend the action on the new centre. The argument in `ZPairPinning` also gives the lattice description of every group element's action.

## The torus and the subgroup

Choose the torus used to define the old fundamental group. Its cocharacter lattice is finite free. The dual embedding is continuous for the evaluation topology because in a fixed basis its diagonal entries are evaluations at lattice elements. Its range is closed, being the intersection of the closed old dual group with the centralizer of the range. Here the closedness of the old dual group follows by taking the fibre of the old Galois L-group at the identity. The range is thus locally compact and Hausdorff. The source is a sigma-compact topological group by `CentreLattice.points_compactness` and `CentreLattice.points_group`. The open mapping theorem applied to the homomorphism onto the range proves that the injection is a topological embedding.

`ZPair.fullRank` establishes the required centralizer equality in the ambient dual group. Restriction to the old centre is dual to the projection modulo the coroot image, by the hypothesis on the old centre. The subgroup `ZPair.pinningSubgroup` projects surjectively by the lift hypothesis. Its elements above the splitting kernel commute with the old dual group by `ZPair.pinningCommutes`, hence with the torus. This supplies the remaining condition on the splitting torus. Finally `ZPair.pinningQuotient` uses that torus and the identity matrices over the kernel to prove the quotient topology. No hypothesis on the local compactness of the Weil group is needed.
