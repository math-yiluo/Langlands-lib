# Pullback on primitive modules from affine point reconstruction

Let \(T,U\) be finite commutative group schemes killed by powers of \(p\)
over a perfect field \(k\) of characteristic \(p\). Assume
`HasAffinePointReconstruction p k U`. The additive equivalence
`finiteHomEquiv` identifies group homomorphisms \(T\to U\) with
\(W(k)\)-linear maps \(M(U)\to M(T)\) commuting with Frobenius and
Verschiebung. Its forward map is pullback of primitive covectors, so
the identity and contravariant composition laws follow from the
corresponding laws for `pullbackCovector`.

This is a formal consequence of affine reconstruction and the fully
faithful Hopf spectrum functor. Given an intertwiner, embed its target
in the full covectors of the coordinate ring \(A\) of \(T\). Reconstruction
at \(A\) produces a unique algebra map from the coordinates of \(U\) to
\(A\) inducing the intertwiner on primitive covectors. Reconstructing
at \(k\) shows that the map preserves counits since all entries of a
primitive covector have zero counit. At \(A\otimes_k A\), the two maps
in the coproduct identity give the same covectors by primitivity of
both the input and its image. Uniqueness there proves the identity.
The resulting bialgebra map corresponds to a group homomorphism under
the affine coordinate isomorphisms. Uniqueness at \(A\) also proves
injectivity of pullback.
