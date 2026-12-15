# Diagonal image from two individual segment estimates

`RealDiagonalSegmentImageStatement` considers two real segments with unitary
discrete parameters. Write $b_i,b_j$ for the real parts of the complex heads
and $t_i,t_j$ for the discrete parameters. Suppose $0\le t_j\le t_i$ and
$|b_i-b_j|\le t_i-t_j$. Only block $i$ changes in the comparison family.

* `RealDiagonalRaisedBlock` requires zero padding, a block exterior shift,
and a central projection from the tensor of the raised block onto the original
block. The target parameter must give the original complex strings after
twisting. For every coefficient with a weight basis satisfying the count bounds
in the chosen frame, the tensor spectrum must satisfy the estimate at $t_i+m$.
* `RealDiagonalFixedBlock` requires scalar central action for a parameter giving
the original strings after twisting. It requires the corresponding padded
estimate at $t_j$ for every tensor multiplicity and every such coefficient.

Under these hypotheses `realDiagonalSegmentImage` supplies the block shift and
`RealExteriorDiagonalImage` for the list of segment exponents. This is an
application of `realDiagonalCountImage`. The proof evaluates the exponent sum
in the order $i,j$ using `realSegmentExponentSupport_sum`. Mapping to real
parts and using `realDiagonalStrings_block` gives the required four strings,
since only the fixed block can need padding. In each block `realDiagonalCountBasis`
gives the weight basis for each fixed pair of counts. Applying the individual
estimate, `realDiagonalBlockTest_of_spectrum`, and `realDiagonalCountTransfer`
then gives both count bounds on the whole tensor.
