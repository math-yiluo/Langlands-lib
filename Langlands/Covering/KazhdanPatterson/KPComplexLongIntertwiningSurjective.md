# Surjectivity of the exceptional long intertwining integral over ℂ

For continuous characters \(\chi_0,\dots,\chi_m\) of \(\mathbb C^\times\) with
`IsKPComplexExceptional m n` and \(m+1\le n\), this module proves that the long intertwining
integral maps the exceptional principal series `principalSeries ℂ (m + 1) χ` onto the principal
series of the reversed characters \((w_0\chi)_i=\chi_{m-i}\), for every Haar measure on the upper
unipotent group. This is the surjectivity half of the fourth assertion of
`KPComplexExceptionalWhittakerStatement` (Kazhdan–Patterson, *Metaplectic forms*, Publ. Math.
IHÉS 59 (1984), Theorems I.6.4(c) and I.6.5(c), complex case). The injectivity half is
`longIntertwining_injective` in `KPComplexLongIntertwiningInjective`.

Throughout, `ds` is `exceptionalData m χ hχ`, \(V\) = `complexStandardModule (m + 1) ds`,
\(V'\) = `complexStandardModule (m + 1) ds.reverse`, and \(A\) is the long intertwining integral
for the measure `entryHaar lebesgueHaar (m + 1)`, written as the trivial-phase integral
`phaseIntegral (trivialPhase m) lebesgueHaar`.

## Bijectivity on \(U(m+1)\)-finite vectors

- `isIrreducibleGKModule_reverse`: the \(U(m+1)\)-finite vectors of \(V'\) form an irreducible
  \((\mathfrak g,K)\)-module. The exceptional data are Langlands-ordered and pairwise unlinked
  (`isComplexLanglandsOrdered_exceptionalData`, `isComplexUnlinked_exceptionalData`), so
  `complexStandardIrreducibleCriterion` makes the standard module of `ds` irreducible, and
  `complexStandardIrreducible_of_perm` transfers irreducibility to the permutation `ds.reverse`.
- `surjective_longIntertwiningKFinite`: `longIntertwiningKFinite` (the restriction of \(A\) to
  \(U(m+1)\)-finite vectors, from `KPComplexLongIntertwiningInjective`) is surjective. It is a
  \((\mathfrak g,K)\)-intertwining map into an irreducible module and is not zero
  (`exists_kFinite_longIntertwining_ne_zero`), so the Library's
  `surjective_of_isComplexStandardIntertwining` applies.
- `longIntertwiningKFiniteEquiv`: the resulting linear equivalence (`LinearEquiv.ofBijective`,
  with `injective_longIntertwiningKFinite`); `longIntertwiningKFiniteEquiv_apply` says it acts
  as `longIntertwiningKFinite`.

## The inverse on smooth vectors of the compact Banach model

Write \(R\), \(R'\) for `ComplexStandardCompactBanach.representation` of `ds` and `ds.reverse`
(acting on the closures, in the continuous functions on \(U(m+1)\) with the supremum norm, of the
restrictions to \(U(m+1)\) of \(V\) and \(V'\)), and \(D(R)\), \(D(R')\) for
their smooth vectors `DerivativeSmoothVectors (matrixModel ℂ (m + 1)) R` with the topology of all
iterated derivatives.

- `inverseSmooth`: the inverse of `longIntertwiningKFiniteEquiv` followed by
  `compactSmoothInclusion ds`, a linear map from the \(U(m+1)\)-finite vectors of \(V'\) to
  \(D(R)\); `isSmoothGKIntertwiner_inverseSmooth` shows it intertwines the actions of \(U(m+1)\)
  and of the complexified Lie algebra.
- `exists_inverseSmooth_extension`: there is a continuous linear map
  \(T\colon D(R')\to D(R)\) with \(T(\mathrm{incl}\,v)=\) `inverseSmooth v` for every
  \(U(m+1)\)-finite \(v\). The argument follows the construction in the Library module
  `ComplexPrincipalSeriesBanachExtension` (whose public statement maps into the Banach space
  only, while here the target is the smooth vectors): `complexPrincipalSeriesWordBound` bounds
  the zeroth derivative of `inverseSmooth w` by finitely many derivative seminorms of \(w\);
  `derivativeCLM_standardWord` converts every iterated derivative of `inverseSmooth v` into a
  zeroth derivative of `inverseSmooth w` for a word \(w\) in \(v\), so each derivative
  coordinate is continuous on the dense subspace `smoothKFinite ℂ (m + 1) R'`
  (`complexSmoothCompactFiniteDensity`); \(D(R)\) is complete
  (`completeSpace_of_isContinuousRepresentation_units`), and `ContinuousLinearMap.extend` gives
  \(T\).

## The long intertwining integral on smooth vectors

- `phaseIntegral_mem_reverse`: \(A\) maps \(V\) into \(V'\) (from `longIntertwining_mem_entryHaar`).
- `longIntertwiningSmooth`: \(A\) as a linear map \(V\to V'\); `coe_longIntertwiningSmooth`
  gives its values.
- `embed_symm_derivativeEquiv`: for \(x\in D(R)\), the compact restriction
  `ComplexStandardCompactBanach.embed` of the smooth vector `(derivativeEquiv ds).symm x` is the
  zeroth derivative coordinate `derivativeCLM … [] x`.
- `exists_norm_embed_longIntertwiningSmooth_le`: there is \(C\ge0\) with
  \(\sup_{U(m+1)}|AF|\le C\sup_{U(m+1)}|F|\) for all \(F\in V\), from the bound
  `exists_norm_phaseIntegral_le` (the exponents of `ds` are strictly dominant,
  `isStrictlyDominant_exponent`).

## Surjectivity

- `exists_phaseIntegral_eq`: every \(h\in V'\) equals \(AF\) for some \(F\in V\). The two maps
  \(\Phi=\mathrm{embed}'\circ A\circ e^{-1}\circ T\) and \(\Psi=\mathrm{embed}'\circ e'^{-1}\)
  from \(D(R')\) to the Banach space of `ds.reverse` (with \(e\), \(e'\) the equivalences
  `derivativeEquiv` between the smooth standard modules and the smooth vectors) are continuous:
  \(\Psi\) is the zeroth derivative coordinate, and \(\Phi\) is bounded by \(C\) times the norm of
  the zeroth derivative coordinate of \(T\) by the supremum bound above. They agree on the dense
  \(U(m+1)\)-finite vectors, where \(T\) inverts \(A\), hence everywhere. Taking \(x=e'(h)\) and
  \(F=e^{-1}(Tx)\), `embed_injective` gives \(AF=h\).
- `longIntertwining_surjective`: the statement's surjectivity assertion. For \(m+1\le n\), every
  Haar measure \(\mu\) on the upper unipotent group (Borel structure) and every \(h\) in
  `principalSeries ℂ (m + 1) (fun i z => χ (m - i) z)`, there is \(f\) in
  `principalSeries ℂ (m + 1) (fun i z => χ i z)` with
  `kpComplexLongIntertwiningIntegral μ f = h`. The proof writes \(\mu=c\cdot\)
  `entryHaar lebesgueHaar (m + 1)` with \(c>0\) (`exists_eq_smul_entryHaar`), identifies the two
  principal series with the standard modules of `ds` and `ds.reverse`, applies
  `exists_phaseIntegral_eq`, and takes \(f=c^{-1}F\).

The module also declares, for its own use, local instances giving the compact Banach model its
normed-group and normed-space structures as a submodule; the normed-space instance avoids a slow
instance search through \(C^\ast\)-algebra structures.
