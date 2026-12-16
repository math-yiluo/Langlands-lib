# Minimal Eisenstein expansions and changes of compact subgroup

`RegularExpansion` describes a meromorphic family regular on the imaginary
axis which agrees with a finite combination of minimal Eisenstein series
with entire coefficients on nonempty open parameter sets arbitrarily far
inside the regular chamber. The open sets are taken in linear coordinates.

`RegularExpansion.unitary` reduces the `UnitaryFunction` property at an
imaginary parameter to the corresponding property for the individual
continued series. The proof chooses a continuation for each square-integrable
inducing vector and a common upper bound for the finitely many regularity
thresholds. The meromorphic identity theorem applied on an open set beyond
that bound identifies the family at the imaginary parameter. The desired
property then follows by stability under finite sums.

For a single series, `MinimalContinuation.unitary_of_levi` adds continuity
and rational invariance to the normalized exponent calculation when all
standard Levi intersections are maximal compact. `MinimalContinuation.unitary`
removes this extra compactness hypothesis for a closed matrix realization of
positive size and a maximal Iwasawa compact. It uses the compact change
argument of `AdelicSquareIntegrableEisensteinStandardization` within the same
standard family. One chooses an auxiliary compact with maximal Levi
intersections and conjugates the archimedean compact. The translated
parameter twist is a finite sum with exponential coefficients. Absolute
convergence justifies summing this identity over rational cosets in a common
regular chamber. Applying `RegularExpansion.unitary` and undoing the right
translation proves the result for the original compact.
