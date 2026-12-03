# The standard scalar intertwining integral for genuine principal series

Let \(F\) be a nonarchimedean local field, \(\sigma\) a central cocycle on
\(\mathrm{GL}_r(F)\) with coefficients in \(\mu_n(F)\), and \(D\) a local
splitting of the cover projection. Assume that \(n\) is nonzero in \(F\).
Fix the faithful coefficient character \(\epsilon\) and the genuine principal
series with inducing datum \(P=(\Omega,\omega')\) of `KPPrincipalSeriesWeyl`.

## Subgroup and measure

Write \(U_+^*\) and \(U_-^*\) for the canonically split unipotent radicals
of the standard and opposite Borels. For a cover element \(g\),
`kpIntertwiningSubgroup` is
\[
        U_+^*\cap gU_-^*g^{-1}.
\]
The Lean definition takes the intersection with the inverse image of the
opposite radical under conjugation by \(g^{-1}\). Both lifted radicals are
closed for the topology from \(D\), and the conjugation is continuous.
`kpIntertwiningBorel` equips the intersection with the Borel structure for
its subspace topology. `exists_kpIntertwiningHaarMeasure` uses closed-subgroup
local compactness and Haar existence to obtain a measure on this carrier.

For \(g\) lifting the permutation matrix of \(w\), the source's subgroup
\(N_+^*(w)\) is the lifted intersection. In type \(A\) the positive
root subgroups in the intersection correspond to pairs \(\alpha\) with
\(w^{-1}\alpha<0\). The definition uses the radicals inside the covering group.

## Integral relation on the actual induced modules

`KPPrincipalSeriesIntertwiner` is the type of complex-linear equivariant
maps between the underlying smooth normalized principal series. Fix a
permutation lift \(g\) over \(w\), a supplied measure \(\mu\) on the Borel
intersection carrier, and a map \(I\) from the series with data \(P\) to
the series with Weyl-twisted data. `HasKPIntertwiningIntegral` says that
for every input vector \(f\) and cover element \(x\), the function
\(a\mapsto f(g^{-1}ax)(1)\) is integrable and
\[
       (I f)(x)(1) = \int_{U_+^*\cap gU_-^*g^{-1}} f(g^{-1}ax)(1)\,d\mu(a).
\]
Both sides use `scalarValue`, evaluation of the outer induced function at
the displayed point and its torus value at one. The integrability condition
expresses absolute convergence of the scalar integral. The source uses Haar
measure, with its normalization specified separately from the relation. At a
fixed measure and lift, `HasKPIntertwiningIntegral.unique` compares the scalar
values of any two such maps. Injectivity of scalar evaluation then gives their
equality on each vector.

## Kazhdan–Patterson instance

For the source instance, choose the primitive \(n\)-th root witness, the
Hilbert pairing \(H\) in the source convention, and the special-linear
pushout with inverse Steinberg symbol \(H^{-1}\). Use `kpPullbackCocycle` with
the determinant correction and parameter \(c\), or the equivalent normalized
representative `steinbergKPCocycle`, and the topology of an open local
splitting. The scalar formula is that of §I.2 with the two-stage evaluation
from §I.1. The proof of uniqueness uses the normalized induction covariance.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984). See §I.2, p. 62 (PDF p. 29), for the inversion subgroup and integral,
§I.1, pp. 57–58 (PDF pp. 24–25), for the realization of the principal series,
and §0.1, pp. 38–43 (PDF pp. 5–10), for the cover and its topology.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
