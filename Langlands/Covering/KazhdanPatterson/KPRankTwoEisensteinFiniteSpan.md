# Finite Eisenstein families for convolved sections

`IsConvolvedFamily` describes one meromorphic family $B$ associated with a section $v$ and a test $f$. The same finite list of square-integrable inducing forms $w_i$ and meromorphic coefficients $b_i$ expands the induced convolution everywhere and gives

$$B(\lambda,g)=\sum_i b_i(\lambda) E(w_i,\lambda,g)$$

in a sufficiently regular region. The meromorphy domain of $B$ contains the entire imaginary axis. Equality to the right convolution there is a separate conclusion of `exists_convolvedFamily`.

The construction adapts the finite expansion in `isWavePacket_rightConvolution_of_premises` to one section before spectral integration. For a minimal parabolic and a left-finite test, `inducedConvolutionFiniteSpan` supplies the forms and holomorphic coefficients. Apply `eisensteinImaginaryContinuationBridge` to the list of forms and sum the products of the coefficients and the continued series. The finite intersection of their domains contains the imaginary axis. The sum of absolute values of the regularity thresholds works simultaneously for all summands. Finally `rightConvolution_eisensteinContinuation_eq` identifies the resulting family with the right convolution of the original continued series at each imaginary parameter. This supplies finite data of the kind needed to study truncation of the ordinary rank-two continuous diagonal.
