# Change of coefficients in the regular module

For a field map $i:k\to L$ over the rationals, `coefficientLattice` is the span over a subring $O$ of $L$ of the image of a lattice in $k\otimes_{\mathbf Q} A$. The intended application extends the reference lattice in the Harris datum to the period field.

Pure tensors show that the coefficient map has spanning image. Hence a central element remains central. Right multiplication preserving the original lattice preserves the new span by linearity. `coefficientTraceOne` applies these facts to the trace-one element and the inverse of its difference from its conjugate, using compatibility with the base-changed involution.

If the original coefficient ring maps into $O$, finite generation and spanning follow from `HarrisKottwitzExtendedLattice`. For a free lattice over a domain with fraction field $k$, the self-duality criterion in that module also applies to compatible forms in finite dimension when the original form is nondegenerate and the extended form is alternating.
