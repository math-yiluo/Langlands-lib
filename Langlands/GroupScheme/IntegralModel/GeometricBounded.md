# Bounding inertia-fixed generic points in a smooth model

`GeometricReduction.exists_containing_model` gives the containment step
of `GeometricReductionStatement`. Write \(K=F^{\mathrm{sep}}\) and let
\(E\subset K\) be the inertia fixed field. Suppose a homomorphism into
\(G(K)\) has Galois-stable image fixed pointwise by inertia. Suppose also
that every point lies in the same conjugate of the integral points of
one model over the spectral integers of \(K\). Then one smooth model over
the integers of \(F\) contains all these points after extension to \(K\).

For each generic regular function, `exists_mul_evaluation_mem_range`
provides a common nonzero integral denominator for its values on integral
points. Dividing the valuation bound by that of the denominator gives
algebraic boundedness. Conjugation preserves it by the finite type
product bound.

Restricting coordinates to the fixed field descends each point to \(E\).
Take the subgroup of \(G_E(E)\) whose extension lies in the given image.
Lifting automorphisms of \(E/F\) to \(K/F\) proves Galois stability of this
subgroup. Choose a closed linear embedding over \(F\). Compatibility of
its matrix entries with scalar extension gives bounds on those entries
over \(K\). A larger bound can be taken from \(F\) by the unboundedness
of its norm. Compatibility of the valuations on \(E\) and \(K\) then
gives bounds over \(E\).

Apply `GeometricReduction.exists_smooth_model` from `GeometricLattice`
to this subgroup. The generic coordinate criterion carries integrality
back up to \(K\), giving the asserted containment.
