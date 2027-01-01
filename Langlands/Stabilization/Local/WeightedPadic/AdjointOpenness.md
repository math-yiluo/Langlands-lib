# Openness on transverse linear slices

`open_lie_slice` treats an injective linear map \(i\) between rational Lie algebras and an open subset \(U\) of its source. Assume that for every \(u\in U\) the sum of the image of \(i\) and the range of \(\operatorname{ad}(i u)\) is the ambient Lie algebra. Then \((g,u)\mapsto g\cdot i(u)\) is open.

The argument refines the derivative calculation in `Endoscopy.LieTrace.AdjointSliceProof` by keeping the group variable in any specified neighborhood of the identity. Write \(W=\operatorname{im}i\) and \(z=i(u)\). Using a generating matrix representation, take the exponential chart \(e\) of `AmbientExponentialProof`. The strict derivative of

\[
 (w,v)\longmapsto e(v)^{-1}\cdot(z+w),\qquad w\in W,
\]

at zero sends \((w,v)\) to \(w+[z,v]\), by `WeylExpChart.hasStrictFDerivAt_orbit` and the commutator identity. Surjectivity gives equality of the image neighborhood filter with the neighborhood filter of \(z\). Continuity at zero constrains both \(z+w\) and \(e(v)^{-1}\) to the chosen neighborhoods.

Finite-dimensionality makes \(i\) a topological embedding. For an open set containing \((g,u)\), take a product neighborhood inside it, express the second neighborhood through the embedding and translate the first back to the identity. Applying the identity-neighborhood result and translating forward by \(g\) gives a neighborhood of \(g\cdot i(u)\) in the image.
