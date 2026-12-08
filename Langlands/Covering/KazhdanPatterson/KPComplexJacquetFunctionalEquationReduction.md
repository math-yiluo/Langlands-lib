# Theorem I.6.6 of Kazhdan–Patterson over ℂ from three subsidiary statements

The theorem `kpComplexJacquetFunctionalEquation_of` proves that
`KPComplexJacquetFunctionalEquationStatement` (Theorem I.6.6 of Kazhdan and Patterson,
*Metaplectic forms*, printed p. 105, with the convergence assertions of Proposition I.6.1, for the
principal series of \(\mathrm{GL}_r(\mathbb C)\)) follows from three statements:

- `KPComplexIntertwiningConvergenceStatement`: convergence of the intertwining integrals on their
  regions, their values in the principal series, and holomorphy in flat families (Proposition I.6.1).
- `KPComplexJacquetEntireContinuationStatement`: the Jacquet integral of a flat family continues to
  an entire function of \(s\).
- `KPComplexSimpleJacquetFunctionalEquationStatement`: the functional equation for a simple
  reflection \(\tau=(i\ i{+}1)\) and entire continuations, on some nonempty open subset of the
  region of \(\tau\).

The theorem assumes these three statements and does not prove them. The theorem
`kpComplexJacquetFunctionalEquationReduction` restates it as a proof of
`KPComplexJacquetFunctionalEquationReductionStatement`, the implication from the three statements
to `KPComplexJacquetFunctionalEquationStatement`.

## Proof

Parts 1–3 of the statement follow directly. Part 1 is
`integrable_kpComplexCoordinateJacquetIntegrand_of_dominant`. Part 2 is an entire continuation from
`exists_isKPComplexEntireJacquetContinuation`. Part 3 is the convergence statement. Part 4 takes
three steps.

1. *Simple reflections, pointwise* (`kpComplexSimpleJacquetFunctionalEquation_apply`). Let
   \(\tau=(i\ i{+}1)\), let \(\Lambda,\Lambda'\) be entire continuations for \(k\) and
   \(k\circ\tau^{-1}\), let \(s\) lie in the region of \(\tau\), and let \(f\) be a
   \(U(r)\)-finite function of the principal series of \((k,s)\). Then
   \[
   \Lambda'_{s\circ\tau^{-1}}(I_\tau f)=c(\tau,k,s)\,\Lambda_s(f).
   \]
   Let \(F\) be the flat extension of \(f\). By
   `exists_kpComplexIntertwiningIntegral_decomposition`,
   \(I_\tau(F_t)=\sum_i c_i(t)G_i(t\circ\tau^{-1})\) on the region. So the left side at \(t\)
   equals \(\sum_i c_i(t)\,\Lambda'_{t\circ\tau^{-1}}(G_i(t\circ\tau^{-1}))\), which is
   holomorphic on the region. The right side \(c(\tau,k,t)\Lambda_t(F_t)\) is holomorphic there
   too (`differentiableOn_kpComplexJacquetFactor`). The two agree on the open set given by the
   simple statement. Since the region is convex and open, they agree on all of it by the identity
   theorem `Langlands.Analysis.Meromorphic.eqOn_of_isPreconnected_of_eventuallyEq`.
2. *All permutations, entire continuations, pointwise*
   (`kpComplexJacquetFunctionalEquation_entire`). This is an induction on the inversion count.
   For \(\sigma=1\), \(I_1f=f\), the factor is \(1\) (`kpComplexJacquetFactor_one`), and two
   entire continuations agree on \(U(r)\)-finite functions. Otherwise write
   \(\sigma=\tau\sigma'\) with \(\tau\) simple and the lengths adding
   (`exists_simpleReflection_mul`). On the region of \(\sigma\):
   - \(I_\sigma f=I_\tau(I_{\sigma'}f)\) (`kpComplexIntertwiningIntegral_mul`);
   - \(I_{\sigma'}f\) is \(U(r)\)-finite in the principal series of
     \((k\circ\sigma'^{-1},s\circ\sigma'^{-1})\);
   - \(s\) lies in the region of \(\sigma'\), and \(s\circ\sigma'^{-1}\) lies in the region of
     \(\tau\) (`mem_kpComplexIntertwiningRegion_of_mul`).
   Apply the induction hypothesis to \(\sigma'\) and step 1 to \(\tau\), through an entire
   continuation for \(k\circ\sigma'^{-1}\). The multiplicativity of the factor
   (`kpComplexJacquetFactor_mul`) then gives the identity for \(\sigma\).
3. *Arbitrary continuations.* Let \(\Lambda,\Lambda'\) be arbitrary meromorphic continuations,
   and let \(F\) be a flat family with \(F_0\) \(U(r)\)-finite. Take entire continuations
   \(\Lambda^e,\Lambda'^e\) and the decomposition
   \(I_\sigma(F_s)=\sum_i c_i(s)G_i(s\circ\sigma^{-1})\). On the flat families \(F\) and \(G_i\),
   the continuations agree with the entire ones on open dense sets \(U_0\) and \(V_i\)
   (`IsKPComplexJacquetContinuation.exists_eq_entire`). Let \(W\) be the region of \(\sigma\)
   intersected with \(U_0\) and with the preimages of the \(V_i\) under
   \(s\mapsto s\circ\sigma^{-1}\), which is a homeomorphism (`isOpenMap_comp_symm`). Then \(W\) is
   open, and it is nonempty because a finite intersection of open dense sets is dense. On \(W\),
   the functional equation for \(\Lambda,\Lambda'\) follows from step 2 for
   \(\Lambda^e,\Lambda'^e\) by linearity.
