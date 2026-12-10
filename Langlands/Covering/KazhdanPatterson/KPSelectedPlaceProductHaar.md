# Selected-place Haar measure in finitely many root coordinates

`KPSelectedPlaceProductHaarStatement` describes the pushforward of the product
of covolume-one adelic Haar measures. The domain of integration consists of
families of adeles integral outside a fixed finite set \(S\). The projection
retains all infinite components and the finite components at \(S\). The
pushforward is the product of the selected local measures, multiplied by the
inverse lattice covolume to the power of the number of root coordinates.
The covolume of the integer lattice uses ordinary Lebesgue measure at the
real places and twice Euclidean area at the complex places. The selected
product uses these same archimedean measures and additive Haar measures giving
the selected finite integer rings volume one.

`kpMapSelectedPlaceProductHaar` uses the singleton-coordinate measure
comparison `kpMapSelectedPlaceHaar`. The adelic integrality condition is a
product of identical one-coordinate conditions. Restricting and pushing
forward therefore both act coordinatewise. The product of scaled measures
has the stated normalization by evaluating on measurable rectangles.
`kpSetIntegralSelectedPlaceProductHaar` gives the integral formula for a
measurable scalar function of all the selected coordinates together.

The formula follows from the additive Haar normalization used by Kazhdan and
Patterson, *Metaplectic forms*, Proposition II.1.2, pp. 109–110. The inverse
lattice covolume relates the covolume-one adelic measure to the product with the
stated local normalizations.
