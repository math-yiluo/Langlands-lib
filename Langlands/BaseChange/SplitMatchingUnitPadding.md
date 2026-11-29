# Split matching with compact open convolution units

`Langlands.BaseChange.splitMatchingUnitPadding` proves
`SplitMatchingUnitPaddingStatement`. For a local test function on
\(\mathrm{GL}_n(F)\) and compatible split product Haar measures, it
constructs an upper split tensor. Its first coordinate is the given
test. Its other coordinates are the same normalized indicator of a
compact open subgroup under which the given test is bi-invariant.
The upper tensor and the given test are concordant. Elliptic support
of the given test gives σ-elliptic support of the tensor.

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
Henniart–Lemaire (2011), I.2.6, printed p. 18. It keeps the given
test at one coordinate and uses convolution units in the others.
