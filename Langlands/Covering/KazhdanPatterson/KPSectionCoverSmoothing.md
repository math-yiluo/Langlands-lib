# Inputs for cuspidal smoothing on a central cover

For a finite central covering and a compatible quotient measure, fix a family
of lifted standard radicals. Assume the quotient subgroup contains the lifted
rational points. `cuspidalSmoothingSpace` consists of the $L^2$ vectors whose
pointwise smoothing by **every** smooth covering test has zero constant term
along each proper standard radical. The space lets one impose the cuspidality
hypothesis in the Hilbert–Schmidt criterion of `KPTraceCoverHaar` on all
vectors of one subspace.

For a single test, radical and argument, the constant term is linear in the
input vector. The quotient convolution kernel expresses each pointwise
smoothing as an inner product. Its restriction to the compact radical
quotient is continuous, as one sees by pulling back under the quotient map
and using rational invariance. Hence the period integral is linear. Intersecting
the closed vanishing conditions from `KPTraceCoverCuspidal` gives a closed
linear subspace.

Assume also right invariance of the covering Haar measure and positivity of
the quotient measure on nonempty open sets. To smooth a right translate of a
vector, right translate the test by the inverse element. This preserves the
test conditions. `quotientConvolution_congr` turns the integral identity in
$L^2$ into equality at every point, proving invariance of the space.

With the smooth dimension and differential commutator data for the base
group, `integral_mem_cuspidalSmoothingSpace` places the image of the
integrated operator for a test $g$ in this subspace whenever all translated
proper radical integrals of $g$ vanish. Further smoothing by $f$ acts by
$f*g$ pointwise, by the integrated convolution identity and the same
congruence lemma. This convolution is a covering test and inherits the
radical condition from $g$ by `KPTraceCoverProduct`, so its smoothing is
cuspidal by `KPTraceCoverCuspidal`.
