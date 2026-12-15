# Coroot coordinates for the truncation estimate

`corootPath` takes a scalar to the constant function on `Fin 1`, applies the relative chart, and uses the inverse ambient chart. Thus `corootPath_apply` recovers exactly the relative parameter, with no rescaling.

`relative_parameter_rootSpan` uses the factorization of the canonical split centre through the maximal split torus from `relativeCentralDirections`. Its composite into the standard parabolic is the split centre lift by uniqueness of factorization. The description `relativeParameterSpace_eq_ker_centralRestriction` and the kernel theorem `restriction_kernels_eq_relativeRootSpans` now identify the torus restriction of a relative parameter as a member of the real root span. Subtraction yields the equal central frequency condition `corootPath_sub_mem` of the uniform truncation estimate.

`corootPairing_eq` compares the coroot in the standard family with the coroot vector used in Arthur truncation. Both projections are transposes of the same restriction to the torus, computed via the standard Levi. In rank one the simple root evaluates to two on its own coroot, giving strict positivity in `corootRay_positive`.
