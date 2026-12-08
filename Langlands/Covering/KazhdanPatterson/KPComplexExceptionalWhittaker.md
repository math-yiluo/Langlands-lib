# Parts (c) of Theorems I.6.4 and I.6.5 of Kazhdan–Patterson over \(\mathbb C\)

`kpComplexExceptionalWhittaker` proves `KPComplexExceptionalWhittakerStatement`
(Kazhdan–Patterson, *Metaplectic forms*, Theorems I.6.4(c) and I.6.5(c), printed pp. 104–105, for
the principal series of \(\mathrm{GL}_{m+1}(\mathbb C)\)). Let \(m+1\le n\), let
\(\chi_0,\dots,\chi_m\) be continuous characters of \(\mathbb C^\times\) satisfying the exceptional
condition `IsKPComplexExceptional m n`, and let \(\mu\) be a Haar measure on the upper unipotent
group \(N\) with its Borel structure. The five assertions of the statement are proved in the
modules of `Langlands.Covering.KazhdanPatterson` named below; this module only assembles them,
using \(0<n\) (from \(m+1\le n\)) where a result needs it.

1. Absolute convergence of the long intertwining integral \(\int_N f(w_0^{-1}ug)\,d\mu(u)\) for
   every \(f\) in the principal series and every \(g\): `integrable_longIntertwining`
   (`KPComplexExceptionalIntegrable`). The principal series is the standard module of strictly
   dominant character data, where the Library's open-cell convergence theorem applies.
2. The long intertwining integral of \(f\) lies in the principal series of the reversed characters
   \(i\mapsto\chi_{m-i}\): `longIntertwining_mem` (`KPComplexLongIntertwining`), from smoothness of
   the phase-twisted open-cell integral and its torus covariance.
3. Injectivity: `longIntertwining_injective` (`KPComplexLongIntertwiningInjective`). This is where
   \(m+1\le n\) is used: it makes the exceptional data unlinked. The long intertwining integral is
   then injective on \(U(m+1)\)-finite vectors, and a convolution argument passes to all smooth
   vectors.
4. Surjectivity onto the principal series of the reversed characters: `longIntertwining_surjective`
   (`KPComplexLongIntertwiningSurjective`). On \(U(m+1)\)-finite vectors the map is a bijection
   onto an irreducible module. Its inverse extends continuously to smooth vectors and is a right
   inverse by density.
5. For every nontrivial unitary character \(\psi\) of \(\mathbb C\): the Jacquet integrand is
   integrable, and the Jacquet integral is a nonzero continuous Whittaker functional of which every
   continuous Whittaker functional is a multiple: `jacquetWhittaker` (`KPComplexJacquetWhittaker`,
   with `KPComplexCompactDifferenceDerivative`), from the Library's open-cell Jacquet integral, its
   analytic continuation, and smooth Whittaker multiplicity one.
