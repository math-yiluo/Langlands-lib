# Assembling the local product of a K-family

`KGroupAssembly.assemble` constructs a [global K-group](LocalProduct.md)
from a K-family, local K-groups and localizations. It assumes that the
index map to the product of the local index sets is bijective and that
the finite-place index sets are subsingletons. For each global component
it also requires the image criterion for the chosen compact opens.
A tuple of points must come from an adelic point exactly when it lies in
the chosen subgroups at almost all finite places.

The finite projection is surjective because any partial tuple can be
extended using one fixed global component. When all infinite places occur
in the projection, equality on those coordinates implies equality on the
whole product by uniqueness at each finite place. Injectivity of the
original index map then gives injectivity of the projection.

The construction applies the [single component](Descent/SingleComponent.md)
adelic base change separately at every global index. Reindexing the
result along the given bijection yields a scheme over the adele ring
for every tuple of local indices. At a tuple coming from a given index,
`product_eq` identifies the scheme and its fibers with that base change
and its specified fibers. Thus the identity isomorphism specializes as
required, and `SingleComponent.injective_atPlace` gives injectivity on
points. The image criterion supplies the remaining field of the
identification.

`GlobalKGroup.withIntegral` keeps these identifications when replacing
compact open subgroups at finitely many places. In both directions of
the image criterion, intersect the cofinite set of places of membership
with the cofinite set where the two families of subgroups coincide.
