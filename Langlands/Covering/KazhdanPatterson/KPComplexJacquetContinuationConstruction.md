# Entire continuations of the Jacquet integral of GL_r(ℂ)

This module works from two of the subsidiary statements of Theorem I.6.6 of Kazhdan and Patterson,
*Metaplectic forms*. The first, `KPComplexIntertwiningConvergenceStatement`, gives convergence and
holomorphy of the intertwining integrals (Proposition I.6.1). The second,
`KPComplexJacquetEntireContinuationStatement`, gives the entire continuation of the Jacquet integral
in each flat family. From these the module builds, for every \(k\), an *entire continuation*
\(\Lambda\) in the sense of `IsKPComplexEntireJacquetContinuation`
(`exists_isKPComplexEntireJacquetContinuation`). It is a family of linear forms \(\Lambda_s\) on
functions on \(\mathrm{GL}_r(\mathbb C)\). For every flat family \(F\), the map
\(s\mapsto\Lambda_s(F_s)\) is entire and equals the Jacquet integral of \(F_s\) at dominant \(s\).

## Construction

1. *Regions.* The regions `kpComplexIntertwiningRegion σ` are open and convex, and they contain the
   dominant region; the region of `Fin.revPerm` is the dominant region
   (`kpComplexIntertwiningRegion_isOpen`, `convex_kpComplexIntertwiningRegion`,
   `kpComplexDominantRegion_subset`, `kpComplexIntertwiningRegion_revPerm`). Two entire functions on
   \(\mathbb C^r\) that agree on the nonempty open dominant region are equal
   (`eq_of_differentiable_of_eqOn_dominant`, by the identity theorem
   `Langlands.Analysis.Meromorphic.eqOn_of_isPreconnected_of_eventuallyEq`).
2. *Integrability.* At a dominant \(s\), the Jacquet integrand of a function of the principal series
   is integrable (`integrable_kpComplexCoordinateJacquetIntegrand_of_dominant`). It is the integrand of the
   intertwining integral of the longest element `Fin.revPerm` at \(g=1\), which converges
   absolutely by the convergence statement, times a continuous character of norm one. So the
   Jacquet integral is additive and homogeneous on the principal series at dominant \(s\).
3. *Linearity in the family.* The flat families for \(k\) form a subspace \(V\). The second
   statement gives an entire \(c_F\) for each \(F\in V\), and by step 1 \(c_F\) is unique. By
   step 2 it is therefore linear in \(F\).
4. *The forms.* For each \(s\), evaluation \(F\mapsto F_s\) is injective on \(V\), because a flat
   family is determined by one member (`IsKPComplexFlatFamily.eq_of_apply_eq`). So it has a linear
   left inverse \(L_s\), and \(\Lambda_s=(F\mapsto c_F(s))\circ L_s\).

## Further results

- An entire continuation is a continuation in the sense of `IsKPComplexJacquetContinuation`
  (`IsKPComplexEntireJacquetContinuation.isKPComplexJacquetContinuation`). Here the domain of
  holomorphy is all of \(\mathbb C^r\) (the private lemma
  `isMeromorphicOn_univ_of_differentiable`).
- Two entire continuations for \(k\) agree on every \(U(r)\)-finite function of every principal
  series of \((k,s)\) (`IsKPComplexEntireJacquetContinuation.apply_eq`). Apply step 1 to the flat
  extension of the function.
- Let \(\Lambda\) be an arbitrary continuation and \(\Lambda^e\) an entire one. On each flat family
  they agree on an open dense set (`IsKPComplexJacquetContinuation.exists_eq_entire`). Let
  \(U\) be the domain of holomorphy of the meromorphic function \(s\mapsto\Lambda_s(F_s)\).
  On \(U\) intersected with the dominant region, both functions equal the Jacquet integral.
  By `IsMeromorphicOn.eq_of_eqOn_isOpen` they agree on all of \(U\), which is open and dense.

The single-family continuation is Jacquet's: H. Jacquet, *Archimedean Rankin–Selberg integrals*
(2009), which cites Wallach, *Real reductive groups II*, Theorem 15.4.1.
