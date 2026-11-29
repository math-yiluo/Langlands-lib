# Assembly of the arithmetic Fourier comparison

Laumon's Fourier transform on the line is the composite of pullback along the
first projection, tensor with the Fourier kernel, compactly supported direct
image along the second projection, and shift by one (Laumon 1987, (1.2.1.1),
p. 141). `arithmeticFourierWeilIsoOfTensorComparison` assembles the operation
comparisons for this composite, given a natural comparison for the tensor with
the kernel on the product line. It uses the chosen arithmetic compactification
of the second projection to compute both direct images.

`arithmeticFourierWeilComparisonOfTensorComparison` deduces the complete
published Fourier comparison proposition from that same tensor comparison for
every finite field, coefficient prime and character. The shift and extension
by zero isomorphisms come from `WeilRealizationOperations`. For an input
extended by zero and shifted, the witness is the specified composite, so the
coherence equality is reflexive.
