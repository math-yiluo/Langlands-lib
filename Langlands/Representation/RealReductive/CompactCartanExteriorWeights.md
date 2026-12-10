# The weights of the exterior power containing the lowest root wedge

`compactCartanWeightSpace` is the intersection of the eigenspaces specified by a form on the compact Cartan. `exists_exteriorAdjointWeightBasis` computes the weights of the exterior power of the adjoint representation in degree \(|\Delta|\), where \(\Delta\) is the positive system.

The exterior products of an ordered Cartan root-space basis are weight vectors. Root multiplicity one pairs the complete set of negative basis labels with the positive roots. Their sum is \(-2\rho_\Delta\). The weight of an exterior basis vector adds the negatives of its omitted negative labels and its selected positive labels to this sum. Both contributions are sums of positive roots. A nonempty such sum is positive on the regular chamber element, so the bottom weight labels only the wedge of all negative vectors.
