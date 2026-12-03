# Independence of the ambient Haar normalization in the Harris real tests

`harrisKottwitzHaarScaling` proves `HarrisKottwitzHaarScalingStatement`.
It transfers the measure-dependent assertions of the Harris real test function
statement from one Haar measure on the actual norm-one section to every Haar
measure on that section. `HarrisKottwitzRealTestsAtMeasure` is that part of
the statement with the ambient measure and coefficient character fixed.

The section is the closed locus \(\nu^2=1\) in the real point group. The
finite-dimensional algebra coordinates give the locally compact Hausdorff
and second countable topology used in Haar existence and uniqueness. Thus a second Haar
measure is \(c\mu\) for a positive \(c\), where \(\mu\) is the original
measure.

Multiplying a test function by \(c^{-1}\) preserves smoothness, compact
support on the section, and covariance. The product of that factor with the
measure factor \(c\) cancels in each vectorwise Bochner integral, so the same
trace-class operators witness the spectral assertions. Membership in the
tempered and discrete-series classes is preserved because the matrix
coefficient \(L^p\) conditions are invariant under multiplication of the
measure by a finite nonzero constant. The same test-function factor
commutes with forming the packet average.

For the orbital assertions, the proof transports the data of a stable class
by scaling all of its quotient measures while using its original
centralizer measures and density scale. The Weil integral identity scales on
both sides. Transporting a given stable class for \(c\mu\) back to \(\mu\) uses
the inverse factor \(c^{-1}\). The orbital integral of the scaled function
against the given quotient measure then equals that of the original
function against the transported quotient measure. Integrability is
preserved under both scalings. This argument applies to every compatible
measure choice and preserves the volume of the compact inner
centralizer in the elliptic formula.

The normalization is derived from the integrated action and the Weil orbital
integrals used in R. Kottwitz, *On the λ-adic representations associated to
some simple Shimura varieties*, Invent. Math. 108 (1992), §§3–4, printed
pp. 658–660 (PDF pp. 6–8), including the trace convention in (4.1).
[Original article](https://doi.org/10.1007/BF02100620)
