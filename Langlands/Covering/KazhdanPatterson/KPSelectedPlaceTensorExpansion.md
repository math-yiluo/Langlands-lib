# Tensor expansion of selected place data

`KPSelectedPlaceTensorExpansionStatement` gives a finite sum of products for a
joint function on a finite set of places. In each coordinate, assume that
the function is left covariant under the chosen left multipliers, that finitely
many representatives cover the local group up to those left multipliers and
the chosen right multipliers, and that the corresponding right translates
span a finite-dimensional space. Each local factor in the expansion belongs
to the span of partial functions obtained by fixing the other coordinates.

`finiteDimensional_kpSelectedPlaceSliceSpan` derives finite dimensionality
from the right translate span. At a local argument written \(p a k\), left
covariance gives the value as the weight at \(p\) times evaluation of the
translate by \(k\) at the representative \(a\). For any fixed complementary
coordinates, the evaluation at each \(a\) is a functional on the translate
span. The local slice is consequently in the image of a linear map from a
finite product of copies of its dual. This gives a finite-dimensional space
containing the slices. `kpSelectedPlaceTensorExpansion` applies
`exists_grid_interpolation` to those slice spaces to obtain the expansion.
