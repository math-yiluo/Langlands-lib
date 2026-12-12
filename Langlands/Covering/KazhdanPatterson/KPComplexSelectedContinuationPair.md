# The simple inverse at a split complex place

`kpComplexSelectedContinuationPair` applies the compact-finite complex scalar inverse to the weighted selected slice of a split local cover. It supplies holomorphic forward and reverse continuations satisfying the selected integral comparisons. On the common strip and an open dense regular set, the reverse value is \(n^2\) times the input with its original height twist.

The proof transports the forward value using `kpComplexSelectedLocalContinuation`. In local Iwasawa coordinates the adelic height is the product of the squared complex diagonal norms raised to the parameter. Hence the flat extension of the scalar forward value gives the reverse weighted family after removing the forward output's height. The swapped weight and exponent give the inverse root denominator. The two inverse Weyl lifts contribute inverse coefficient factors, so the scale in `kpComplexScalarContinuationPair` also holds in the covered coordinates.
