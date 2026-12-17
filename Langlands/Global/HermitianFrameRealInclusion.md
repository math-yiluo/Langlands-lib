# The unitary line inside the real slice

For the adjoint τ of a nonsingular line coefficient a,
`IsFrameAdjoint.realInclusion` sends an isometry of the real line to the
same unit viewed as a τ-similitude of multiplier one. The line identification
of `HermitianLineUnitary` and the kernel description `unitaryEquivKernel`
give this image exactly. The underlying unit recovers the input and induces
the line topology. In the slice the multiplier is ±1, so its positive locus
is the open image. Haar measure therefore pulls back to Haar measure.

For a nonzero finite dimensional rational algebra the line Lie algebra and
the real slice Lie algebra use the same skew space. In each basis the
inclusion maps the exponential box of `HermitianLineExponential` onto
`realSliceExponentialBox`, since the exponential units coincide.
`IsFrameAdjoint.density_realInclusion` applies the resulting measure equality
for positive half-widths and the trace matrix formula to transport the
limit in `HasSliceTraceDensity` with its original scale.
