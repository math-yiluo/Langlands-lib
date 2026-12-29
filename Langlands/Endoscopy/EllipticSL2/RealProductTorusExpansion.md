# Determination of mixed torus distributions

This module studies `torusExpansion` from `RealProductQuadraticExpansion`
on arbitrary `PureTorus` tests, consisting of real torus tests and one
Schwartz–Bruhat test on a finite set of finite places. It combines the real
product bumps of `RealProductRows` with finite separation from
`RealProductFiniteTests` and joint approximation from `RealProductGlobalRows`.

Let \(r\) select a nonempty finite family of distinct real places of a
number field, with \(d\) nonsquare at each selected place. Let the finite
coordinate window \(W\) be open. `torusRows` evaluates the real and finite
parts of a test at the same regular rational row in that window.
For a family \(z_j\) of real torus tuples, a finite assignment \(\pi\)
of masses to tuples, regular coefficients \(b\) and local masses \(c_k\),
the expansion at the test \((g,f)\) is

\[
  \sum_v b_v f(v_{\rm fin})\,\mathrm{ev}(g,v_{\rm real})
  +\sum_k \mathrm{finiteDistribution}(c_k,f)\,\mathrm{ev}(g,z_{\pi(k)}).
\]

## Which coefficients can be recovered?

Suppose the \(z_j\) are distinct central tuples, indexed by a finite set.
`torusExpansion_eq_iff` compares two expansions with the same \(z_j\),
allowing different mass index sets and assignments. Equality on **all**
pure tests holds precisely when \(b=b'\) and

\[
  \sum_{\pi(k)=j} c_k = \sum_{\pi'(k')=j} c'_{k'}
  \qquad\text{for every }j
\]

as finitely supported functions on local rows. This is a uniqueness
statement about distributions on the full test space. It does not infer
coefficient equality from values on a single family of translates.

`isolate_regular` puts a product bump inside the open regular locus away
from the real images of the other rows in a finite set. A single real
place suffices for injectivity of real localization. A finite test equal
to one at the specified local row completes the isolation. Applying this
to the union of the two regular supports recovers every regular coefficient.
After cancellation, a product bump separating one central tuple from all
the others and `finiteDistribution_injective` recover its mass. This proves
`torusExpansion_injective` for the identity assignment. The general
criterion follows by summing along the fibres in `torusExpansion_collect`.

## Determination from regular evaluations

For globally nonsquare \(d\), `torusExpansion_interpolates` holds for
arbitrary projected points, including repeated or noncentral ones.
`interpolate_factor` combines real evaluation at each point with the
interpolable finite distribution. Summing over the finite mass index set
and adding \(b\) to the interpolating coefficients gives the result.
Consequently finite combinations of torus tests with the same regular row
values give the same expansion values by `Interpolates.finiteSums.eq`.
