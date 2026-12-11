# Comparison of Weil kernel scales from real trace boxes

`realSliceTraceBoxRatio` divides the real slice exponential box mass by
the corresponding special unitary exponential box mass and the central
coordinate volume. `SimilitudeRealKernelDensity` gives its limit in
terms of the central trace Gram determinant when both real measures
have trace density one.

`eq_weilKernelTraceScalars_of_finiteFiberMass` compares the scales of
two Weil kernel measures relative to the products in
`SimilitudeSliceKernelTraceProduct`. It assumes the same target Haar,
matched open finite adelic sets with constant positive finite kernel
fiber masses, and a common positive finite factor from each finite
fiber mass to the corresponding ambient finite mass.

For small real boxes, the real and finite image equalities give the
same image in the adelic target. The two rectangle mass formulas
follow from Weil integration and the product description of each
kernel fiber. Cancelling the finite fiber mass makes the real
ambient-to-kernel ratio a scalar multiple of the common image mass
divided by the common finite factor. Multiplying each box ratio by
the other group's scale gives equal functions for all sufficiently
small positive radii. The central Gram matrices agree by
`realCentralSkewTraceForm_toMatrix_twist`. The common limiting
central density is positive, so uniqueness of limits forces the
scales to agree.
