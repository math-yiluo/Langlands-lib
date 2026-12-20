# Compact regular models and Hilbert–Schmidt averages

Let `X` be a compact group, `ν` a Borel probability measure, and `E` a finite-dimensional complex Hilbert space. The operator `compactRightConvolution ν E f` on `L²(X, E)` has continuous kernel `f(x⁻¹y) id` for a continuous scalar function `f`. It is Hilbert–Schmidt by `isHilbertSchmidt_finiteDimensionalKernelOperator`.

For the interpretation by translates, take `X` second countable and `ν` weakly regular and invariant on both sides. Suppose `φ` is a continuous map into `L²(X, E)` and for each `k` the class `φ(k)` is represented by `x ↦ v(xk)`. Then `compactRightConvolution_apply` identifies the value on `v` as

$$\int_X f(k)\,\varphi(k)\,d\nu(k).$$

For a continuous vector `u`, one can first integrate its translates in the uniform norm, evaluate at `x`, and substitute `y = xk` by left invariance. For arbitrary `v`, the difference between the operator applied to `u` and the displayed integral has norm bounded by `‖f‖∞ ‖u - v‖₂`. This follows from right invariance, which makes translation isometric on `L²`. The estimate extends to every `u` by density, so taking `u = v` gives the claimed equality. No common exceptional set for all `k` is required.

For `X` also Hausdorff, `HasHilbertSchmidtAverages.of_regular` applies the formula to the restriction along `j : X → G` of an action `σ` on a Hilbert space `H`. Assume these operators act isometrically with continuous orbits, and there are bounded linear maps `J : H → L²(X, E)` and `P : L²(X, E) → H` with `PJ = id`. If `J` takes the actions `σ(j(k))` to right translations, the average on `H` equals `P` composed with the kernel operator and `J`. The ideal property gives the Hilbert–Schmidt conclusion. Continuity and linearity in `f` follow from `compactFibreIntegral` on the whole compact space. For an isometric `J` its adjoint supplies `P`, as in `HasHilbertSchmidtAverages.of_isometry`.

This criterion is derived to verify the compact averaging hypothesis for inducing spaces that admit such a regular model. It makes no finite-dimensionality assumption on `H`.
