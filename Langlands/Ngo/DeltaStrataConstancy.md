# Constancy from comparisons over local rings

`delta_on_strata` concerns an extension-invariant geometric function on a
scheme \(A\), a map \(p:N\to A\) and a second map \(r:P\to A\). Suppose that
for every map from the spectrum of a local ring into \(N\), the geometric
values after composing with \(p\) agree. By `delta_of_local_constancy` this
agreement holds on all scheme points of that spectrum. Indeed, use an
algebraic closure of each residue field and apply `deltaGeometricPoint`.

On a piece of a radicial stratification of \(N\times_A P\to P\), take the
value at the image in \(A\) of the generic point. For any point of the
piece, the generic point specializes to it by integrality. Surjectivity
gives a point over the generic point. Finiteness makes the projection from
the inverse image closed, so this specialization lifts from that chosen
point. The two lifted points come from the spectrum of the local ring at
the specialized point by `Scheme.range_fromSpecStalk`. Projecting to \(N\)
and applying the local equality proves the claim since the two maps to
\(A\) agree on the pullback. This argument only uses the finite surjective
part of the restriction on each integral piece.

`defect_on_strata` applies this argument to `fibrewiseNormalizationDefect`.
The group order remains a unit under the map from the ground field to each
local ring. Over an algebraically closed field an equivariant normalization
exists by `normalizationGeometricPoints`. Comparing its identity point and
an extension point by `local_constancy` proves extension invariance. Over
\(N\) the assumed existence of equivariant simultaneous normalizations after
pullback supplies the same local calculation, so `delta_on_strata` applies.
