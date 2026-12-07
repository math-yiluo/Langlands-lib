# The real exponential under norm-one normalization

The multiplier of the chart exponential `D.pointsExp C X` is \(\exp(d\nu(X))\). Its positive normalizing scalar is therefore \(\exp(d\nu(X)/2)\). The scalar commutes with the real Lie direction, so the addition rule for `realExp` identifies the normalized exponential with the exponential of \(X-\frac12d\nu(X)1\).

`multiplierKernelDirection` constructs this Lie direction in the multiplier kernel by checking its sum with its image under the involution. `normOneProjection_pointsExp` compares the algebra and multiplier coordinates of the two group elements using the chart exponential identities from `SimilitudeArchimedean`. The projection of Lie directions commutes with real scalar multiplication, so `normOneProjection_pointsExp_smul` gives equality of the projected exponential curve and the curve defined by `normOnePointsExp` on the multiplier kernel.

`harrisUnitaryLieProjection_realTensor_matrices` identifies the matrix tuple of the complex Lie projection on \(1\otimes X\) with the real matrix chart of `multiplierKernelDirection D X`. The real chart preserves subtraction and scalar matrices, so both sides subtract \(\frac12 d\nu(X)\) times the identity from the chart of \(X\).
