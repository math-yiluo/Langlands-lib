# The invariant form of a similitude archimedean tensor factor

`AutomorphicTensorFactors.archimedeanHilbertSlice` inserts a fixed finite
vector into the joint tensor realization and takes the underlying
canonical Hilbert-space vector. A nonzero finite vector gives an
injective slice by `tensorSlice_injective`.

`AutomorphicTensorFactors.archimedeanUnitarizable` assumes positive rank
division data and the joint realization of the finite vectors of a
closed irreducible canonical Hilbert-space summand. It pulls back the
Hilbert inner product through an injective slice. An element of the
archimedean centralizer factors as an element of the compact part and a
positive split scalar. The compact part preserves the form by
`JointAutomorphicFormsRealization.compactTransport` and unitarity of
right translation. The positive scalar acts trivially by
`positiveRealScalar_trivial`.

For a real Lie element, `JointAutomorphicFormsRealization.lieTransport`
identifies the operator on the slice with the derivative of the
Hilbert action on the corresponding finite vectors. These vectors are
smooth under the real group by `adelicL2FiniteVectorSmoothness`.
Differentiating inner product invariance by
`SmoothFunctionalOrbit.inner_lieDerivative_eq_neg` gives the
skew-symmetry required by `HarishChandraPair.IsUnitarizable`.
