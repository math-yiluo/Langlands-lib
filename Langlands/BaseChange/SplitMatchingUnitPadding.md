# Split matching with compact open convolution units

`Langlands.BaseChange.splitMatchingUnitPadding` proves
`SplitMatchingUnitPaddingStatement`. Let \(F\) be a nonarchimedean local
field and \(f\) a locally constant, compactly supported test function on
\(\mathrm{GL}_n(F)\). The split algebra is the product of \(l+1\) copies of
\(F\) with its cyclic shift, and the Haar measures on \(\mathrm{GL}_n(F)\)
and on \(\mathrm{GL}_n\) of the split algebra are compatible in the sense of
`IsSplitProductHaar`. The statement constructs an upper split tensor. Its
first coordinate is \(f\). Its other coordinates are the same normalized
indicator of a compact open subgroup under which \(f\) is bi-invariant;
such a subgroup exists because \(F\) is nonarchimedean. The ordered
convolution of the coordinates is \(f\), and the upper tensor and \(f\) are
concordant. Regular elliptic support of \(f\) gives σ-elliptic support of
the tensor.

The normalized indicator is a convolution idempotent, and right
convolution by it fixes the given test. Thus the ordered convolution
of the factors is the original test, and `splitMatching` supplies
concordance. If the tensor is nonzero at an upper element, its later
coordinates lie in the compact open subgroup. Their ordered product
is also in the subgroup. By right invariance, evaluation of the
original test at the ordered product of all the coordinates equals
its nonzero first-coordinate value. The ordered product is an
associated norm, by the cyclic product norm formula in degree one
on each factor. This proves the support implication.

The construction specializes split transfer via convolution in
Arthur–Clozel (1989), Chapter 1, §5, printed pp. 48–49, and
Henniart–Lemaire (2011), I.2.6, printed p. 18. Arthur–Clozel's passage
also covers archimedean completions; the padding by compact open units
here is restricted to nonarchimedean \(F\). It keeps the given test at one
coordinate and uses convolution units in the others.
