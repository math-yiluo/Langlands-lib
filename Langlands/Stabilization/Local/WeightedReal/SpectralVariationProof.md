# Smooth variation by division on one spectral line

`spectralVariation` proves `SpectralVariationStatement`.

## A smooth function giving the finite limits

For smooth \(F(v,t)\), the difference \(F(v,t)-F(v,0)\) vanishes on
the hyperplane \(t=0\). Apply `GMFamily.smooth_factor_hyperplanes` to
this one hyperplane and absorb the factor \(i\) into the quotient.
This gives a smooth \(r\) with \(F(v,t)=F(v,0)+t r(v,t)\).

`smooth_finite_part` constructs a smooth \(g(v)\) agreeing with every
finite limit of \(F(v,t)/t^N\) as \(t\) tends to zero through nonzero real
numbers. For \(N=0\) take the restriction to \(t=0\). For \(N>0\), apply
the construction at order \(N-1\) to \(r\). Indeed, at any \(v\) where
the limit exists, multiplication by \(t^N\) shows \(F(v,0)=0\). Thus
the two quotients coincide off zero for that \(v\).

`smooth_ray_limits` applies this to a finite sum with possibly different
pole orders \(n_j\). Take \(N=\sup_j n_j\) and sum the numerators after
multiplying each by \(t^{N-n_j}\). A limit along the original filter
is also a limit on the chosen line. The latter approaches the filter
from a nontrivial filter, so the former filter is nontrivial as well.

## Application to the chamber and face sums

For `cM`, choose a spectral direction off the root walls using
`GMFamily.ae_offWalls`. The homogeneity of each theta factor makes all
nonzero scalar multiples of this direction regular. The pole order used
for a chamber is the cardinality of its simple roots. At every parameter
where the entries are a family, `GMFamily.smoothExtension` gives existence
of the ordinary spectral limit. Hence `smooth_cM_zero` identifies it with
the constructed smooth function.

For `dPrime`, start with any direction in `primeRegular`. Restriction and
projection commute with scaling. Each face evaluation is therefore smooth
along this line jointly with \(v\), including the case of a zero evaluation
when no chamber is available. Both theta factors are homogeneous, so the
nonzero multiples remain regular. `prime_expansion` adds their two degrees
in each summand. Applying `smooth_ray_limits` and uniqueness of a limit
identifies `comparisonPrime` with the resulting smooth function at every
parameter where the limit exists.
