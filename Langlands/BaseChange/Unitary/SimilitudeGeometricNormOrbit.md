# Geometric conjugacy in a norm fibre

The zeroth component of a cyclic tuple's ordered norm is its ordered product, by iterating the cyclic permutation. This uses the same component calculation as `SimilitudeArchimedeanNormConjugacy`. Projecting a norm conjugacy to that component and applying `cyclicTupleConjugacy` produces a twisted conjugator.

To obtain these coordinates on actual points, commute the tensor factors of the Weil test algebra and apply `IsCyclicAlgebra.exists_splitCoordinates_baseChange`. The resulting evaluation maps carry conjugation on the extension factor to rotation of the indices. The affine points equivalence for products then realizes the same shift on points.

Two points with the same stable norm target have geometrically conjugate ordered norms by transitivity. Compatibility of the ordered norm with coefficient extension lets us apply the cyclic calculation over the algebraic closure. This argument requires no regularity of the target.
