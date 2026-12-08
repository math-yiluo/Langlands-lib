# The uniformizer-power system for the Harris λ-factor

The rational coefficient prime \(\ell\) is nonzero and is a nonunit in
the coefficient valuation ring \(\mathcal O_\lambda\). The discrete
valuation ring gives a uniformizer \(\pi\) and a positive exponent \(e\)
such that \(\ell\) and \(\pi^e\) are associated.

The construction `cmHarrisUniformizerReduction` projects a system of
étale sheaves from the product of valuation rings to
\(\mathcal O_\lambda\). It then fills in the intermediate quotients by
powers of \(\pi\) and indexes the positive powers starting from the
zeroth stage. If the original transitions have the cokernel property for
powers of \(\ell\), projection preserves that property. After replacing
\(\ell\) by its associated power \(\pi^e\), the interpolation theorem
gives the transition cokernel property at the intermediate powers.

`cmHarrisUniformizerCohomologyIso` identifies the λ-adic cohomology space
computed from the original system with the one from the uniformizer
reductions. The proof commutes projection with étale cohomology and its
inverse limit, uses the coinitial exponent reindexing and successor
shift, and identifies the two successive scalar extensions with
extension along the composite to \(K_\lambda\).
