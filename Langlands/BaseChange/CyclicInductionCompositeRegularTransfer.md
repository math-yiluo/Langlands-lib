# Transfer of regular tests to a cyclic product algebra

Let \(D/F\) be a cyclic extension of nonarchimedean local fields of
characteristic zero of degree \(q\), and let \(E\) be a cyclic
\(F\)-algebra with product coordinates \(D^{p+1}\) in which the
generator shifts the factors and wraps by the generator of \(D/F\).
Assume the transfer character has kernel the norm subgroup from
\(D\), and the given sign eigenvector has nonzero first coordinate.
Fix lower Haar measure and the upper measure that in product
coordinates is normalized Levi Haar measure.
`cyclicInductionCompositeRegularTransfer` supplies a Schwartz–Bruhat
matching function on \(\mathrm{GL}_m(E)\) for every regularly
supported lower test.

A single lower conjugation and change of indices identifies the
restriction embedding with the restriction of the block diagonal
embedding over \(D\). It preserves the determinant character and
regularity. The lower test in those coordinates has a field transfer
on \(\mathrm{GL}_{m(p+1)}(D)\), using Haar measure that gives the
integral points volume one. Its normalized constant term along
the product Levi is Schwartz–Bruhat. In the product coordinates
this constant term gives the upper member of the original matching
pair by `areWeightedTransferMatching_compositeConstantTerm`.

The constant-term step is the composite-algebra descent in
Henniart–Herb, §7.8.
