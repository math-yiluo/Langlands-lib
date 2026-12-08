# Unit normalization in a product with an involution

Let \(s\) be a self-adjoint element of a product of groups with an involution reversing multiplication. Suppose the involution's value at coordinate \(i\) depends only on the coordinate \(c(i)\), where \(c\) is an involution of the index set. The definition `productUnitNormalization` chooses \(g\) with \(gs g^*=1\) given normalizations at the fixed coordinates.

On each two-element orbit, the proof takes \(g\) to be the inverse of \(s\) at the smaller coordinate and the identity at the larger one. At the smaller coordinate \(g^*\) is the identity. At the larger coordinate \(g^*\) is the inverse of \(s\) by self-adjointness. At each fixed coordinate the proof takes the supplied normalizing value.
