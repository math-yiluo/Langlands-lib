# Compact averaging of the Levi slice of a twisted section

`compactLeviSectionAverage v φ s m k g₁ g₂` is the average of the twisted
section `twisted φ s` at
`leviEmbedding (m * localLevi F r t v (b * g₁) (a * g₂)) * k`, where `b` runs
over the integral subgroup of the rank `r + 1` block and `a` over that of the
rank `t + 1` block at the finite place `v`, each with its probability Haar
measure.

## Hypotheses of `compactLeviSectionAverage_eq`

The theorem `compactLeviSectionAverage_eq` assumes:

- `IsSphericalSectionOutside T T' S φ`: the section is built from the cuspidal
  realizations `T` (rank `r + 1`) and `T'` (rank `t + 1`) and is spherical
  outside the finite set `S`;
- the place `v` lies outside `S`;
- a cuspidal spectral presentation `D` of `T` and a cuspidal spectral
  presentation `Dd` of `dualRealization T'`, with `v` outside the exceptional
  set of `D` and outside the exceptional set of `Dd`;
- tuples `α : Fin (r + 1) → ℂˣ` and `β : Fin (t + 1) → ℂˣ` enumerating the
  spectra that `D` and `Dd` present at `v`, i.e.
  `Eigenvalues.ofTuple α = D.spectralSystem.eigenvalues v _` and
  `Eigenvalues.ofTuple β = Dd.spectralSystem.eigenvalues v _`;
- a uniformizer `π` and the residue cardinality `q` of the completion of `F`
  at `v`, which fix the normalization of the scalar Borel spherical
  coefficients;
- a point `k` of the standard compact subgroup.

The exclusions from the two exceptional sets are separate conditions. Sphericity
of the section gives fixed vectors at `v`, but a presentation may have `v` in
its exceptional set and then gives no spectrum there. The second tuple
enumerates the spectrum of the dual realization of `T'`, not of `T'`.

## The formula

Under these hypotheses `compactLeviSectionAverage v φ s m k g₁ g₂` equals the
product of

- `levFactor s (localLevi F r t v g₁ g₂)`, the local height and modulus factor;
- `averagedBorelSphericalSection E hπ hq α g₁`, the normalized spherical
  coefficient of the scalar Borel principal series with parameter `α` at `g₁`;
- `averagedBorelSphericalSection E hπ hq β g₂`, the same coefficient with
  parameter `β` at `g₂`;
- `twisted φ s (leviEmbedding m * k)`, the original twisted section at the
  base Levi and the compact point.

## Proof

`exists_isSliceSum` expresses the normalized Levi slice at `k` as a finite sum
of products of cuspidal vectors of `T` and of `dualRealization T'`, spherical
outside `S`. The determinant norms of the compact factors `b` and `a` are one,
so `levFactor_mul` and `levFactor_localLevi` give the same scalar factor
`levFactor s (localLevi F r t v g₁ g₂)` at every point of the average.

Each product in the sum is integrable on the compact Levi, since its factors
are continuous functions on compact groups. Integrating a product separates
the two probability Haar measures. `averagedCuspidalCoefficient_eq`, applied
with `D` and `α` to the first factor and with `Dd` and `β` to the second,
makes each factor the value at the base Levi times the corresponding spherical
coefficient. Both coefficients are independent of the term in the slice sum.
Factoring them out leaves the original twisted section at the base Levi and
the compact point.
