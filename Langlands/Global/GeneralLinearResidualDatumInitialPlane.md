# Initial integral in singleton coordinates

`datumSingletonChart` assigns the $i$-th block to a length-one interval of rank $d_i+1$. Its centre space is `DatumCentreSpace d`. Since the interval exponent of a singleton is zero, the Euclidean plane parameter at real base $u$ and imaginary coordinate `datumSingletonEquiv d x` is the original `datumCentrePoint d u x`.

`DatumGramContour.initialPlaneKernel` pulls the compact average back to the Euclidean space. Under `IntegrableInitialKernel`, `exists_initialPlane_scale` proves that these coefficients are integrable for Euclidean volume and the averaged pairing is a common positive scalar times the finite sum of the corresponding plane entries. Both assertions follow from `HeightIntervalChart.exists_centreEntry_scale`, applied to `integrable_averagedKernel` and the parameter identity. The scalar is independent of the real base, test functions and Weyl index.

`HasHigherDatumContourExpansion.of_initialPlanes` reduces the higher datum expansion to membership of this Euclidean sum in `intervalGramSpan` on some plane beyond each prescribed regularity threshold, assuming integrability of the Euclidean coefficients there. The proof takes the threshold from `exists_integrableInitialKernel`, supplies that integrability and absorbs the scalar by linearity. It leaves the deformation of the sum as a hypothesis.
