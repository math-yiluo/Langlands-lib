# Trace class and character factorization for the spherical test

`kpLinearSphericalTest` acts on the canonical closure of an ordinary
cuspidal realization trivial on the split centre. For a finite set $V$ it
first projects onto the simultaneous spherical space at infinity and outside
$V$, then applies the product of the local test operators on $V$. The tests
use the absolute value completion model and the specified continuous field
isomorphisms in both directions.

## Finite levels and trace class

`exists_kpFiniteTestProduct_level` applies to norm-preserving actions with
continuous local orbits and commuting actions at distinct selected places.
At each place choose a compact open subgroup for which the Schwartz–Bruhat
test is bi-invariant. Left invariance of the test and Haar measure shows
that translating the integrated operator on the left by this subgroup fixes
it. Indeed, move the bounded translation through the integral and change
variables by left multiplication. For the product, commute the translation
past each earlier factor until reaching its own place. The same commutation
under the integral gives `kpFiniteTestProduct_comm` for any bounded operator
commuting with the selected local actions.

In the cuspidal closure the spherical projection commutes with the finite
product by this last lemma. Thus the product after projection still lands
in the simultaneous spherical space. Pull back the local open levels through
the completion isomorphisms. Together these conditions put the image in
`kpLinearLevelSpace`, which is finite-dimensional. This proves
`kpLinearSphericalTest_traceClass` for every tuple of tests.

## Nonvanishing and the character product

Suppose the simultaneous spherical projection is nonzero, as holds for all
sufficiently large $V$ under sphericity at infinity. The trace-class result
allows `exists_kpLinearSphericalProjection_trace_ne_zero` to supply a test
with nonzero trace. Given irreducible admissible local models $\tau_v$ for
the selected components, `exists_kpLinearClosureTestProduct_factor` then
gives a single nonzero complex number $b$ with
$$
  \operatorname{tr}(\mathrm{kpLinearSphericalTest}(f))
  = b \prod_{v\in V}\Theta_{\tau_v}(f_v)
$$
for every tuple $f$, using the supplied Haar measures. This calculation
concerns one cuspidal closure. It gives no trace-class assertion on the
whole discrete spectrum.
