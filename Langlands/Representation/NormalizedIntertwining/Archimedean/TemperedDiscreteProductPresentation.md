# Tempered blocks as products of discrete-series blocks

`realStandardBlock n ds` realizes the real standard module for a list `ds` as a
`Block ℝ n`. Its underlying subspace consists of smooth functions on
\(\mathrm{GL}_n(\mathbb R)\), with the standard right translations and Lie
derivatives. The moderate-growth estimate uses the compact Banach action from
`RealStandardCompactBanachAction`. The operator norm of this action is bounded
by a power of `unitHeight` by `exists_norm_le_unitHeight_pow` in
`BanachModerateGrowth`. Evaluating the translated compact function at the
identity gives the required pointwise estimate.

`complexStandardBlock n ds hn hlen` gives the corresponding function block
over \(\mathbb C\) when \(n>0\) and `ds.length = n`. The estimate
`ComplexGodement.exists_height_bound_standard` from
`ComplexGodementStandardGrowth` bounds each function by a power of
`complexMatrixHeight`. Each entry of \(g\) and \(g^{-1}\) is bounded in norm by
`unitHeight g`, so `complexMatrixHeight g` is at most
\(2n^2\,\texttt{unitHeight}(g)^2\).

`real_tempered_discrete_product` and `complex_tempered_discrete_product` apply
to an irreducible admissible block with a tempered Langlands parameter in the
respective system. Each produces a block shape and a family of irreducible
admissible blocks satisfying `IsDiscreteSeriesBlock` for the chosen system,
together with an `IsProductPresentation` of the original block with all twists
zero. This means a bijective \((\mathfrak g,K)\)-map from the \(K\)-finite
normalized induction of that family onto the \(K\)-finite space of the block.

The proof uses the entries of the tempered list in order, taking their ranks
as block sizes over \(\mathbb R\) and using size one over \(\mathbb C\).
Tempered standard irreducibility applied to singleton lists gives
irreducibility of their standard blocks. Admissibility comes from
`realStandardAdmissible` in `RealStandardModuleAdmissible` and
`PrincipalSeries.isAdmissibleGKModule_principalSeriesRep` in
`PrincipalSeriesAdmissible`, respectively. The identity map supplies their
singleton Langlands parameter maps. The vanishing real parts of the exponents,
and positivity of the weight of each real induced entry in the real Langlands
parameter, give the discrete-series conditions.

`exists_realInducedEquiv` in `LeviRealStandard` and `exists_complexInducedEquiv`
in `LeviComplexStandard` identify the induction of these blocks with the
standard module of the original list. The original parameter map from that
standard module has invariant kernel and range. Irreducibility of both modules
and nonvanishing of the map force its kernel to be zero and its range to be the
whole target. Composing with the inverse induction equivalence produces the
product presentation.

The construction derives the presentations from the Library's tempered standard
irreducibility and induction equivalences. The discrete-series condition is
the singleton-parameter predicate of `NormalizingFactor`, modeled on
Mœglin and Waldspurger, *Le spectre résiduel de GL(n)* (1989), §I.3.
