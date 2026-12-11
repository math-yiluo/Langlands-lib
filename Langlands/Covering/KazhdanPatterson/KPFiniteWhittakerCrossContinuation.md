# The continued cross ratio of the Eisenstein Whittaker coefficient

In the setting of `KPFiniteWhittakerGlobalCrossRatio` (a totally imaginary field \(K\), sections
\(f, f'\) of `kpEisensteinSections D c σ hOpen hπ hA hσ ω` factoring with the same finite part
\(G\) and complex components \(F_v(s_v)\), \(F'_v(s_v)\) from flat families, and a nontrivial
character \(\psi\) of \(\mathbb A_K/K\) standard at the complex places), let

- `Eis` be a continuation of the Eisenstein series: `Eis ν f = kpEisensteinSeries D σ (F ν)` for
  every flat Borel family \(F\) through \(f\) whenever the shifted exponent
  \(l + \operatorname{Re}\nu\) is dominant (`IsKPEisensteinDominant`), as in Theorem II.2.3;
- \(U\) be a set on which \(\nu \mapsto W(\mathrm{Eis}\ \nu\ f)\) and
  \(\nu \mapsto W(\mathrm{Eis}\ \nu\ f')\) are meromorphic (`IsMeromorphicOn`), where \(W\) is the
  Whittaker coefficient `borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily …) ψ · 1`;
- \(c_v, c'_v\) be entire functions equal to the complex Jacquet integrals
  `kpComplexCoordinateJacquetIntegral` of \(F_v(t)\), \(F'_v(t)\) on the open dominant region
  `kpComplexDominantRegion r` (such continuations exist by `kpComplexJacquetEntireContinuation`).

The module proves `kpEisensteinWhittaker_mul_prod_entire_comm`: for every \(\nu \in U\),
\[
W(\mathrm{Eis}\ \nu\ f) \cdot \prod_v c'_v(s_v + \nu) =
W(\mathrm{Eis}\ \nu\ f') \cdot \prod_v c_v(s_v + \nu).
\]
This extends the identity of `KPFiniteWhittakerGlobalCrossRatio` from the range of convergence to
the whole domain of the continuation. It is the form in which Kazhdan and Patterson,
*Metaplectic forms* (Publ. Math. IHES 59, 1984), §II.2, pp. 121–122, use the factorization of
\(\Psi(\omega, f)\) for the continued Eisenstein series, and an internal step, not a literature
statement.

Auxiliary results:

- `exists_mem_kpEisensteinConvergenceSet_add_mem_kpComplexDominantRegion`: for finitely many
  \(s_v\) there is \(\nu\) in `kpEisensteinConvergenceSet l` with every \(s_v + \nu\) in the open
  dominant region, namely \(\nu_i = -M i\) for \(M\) large.
- `isOpen_kpEisensteinConvergenceSet_inter_dominant`: the set of such \(\nu\) is open.
- `differentiable_prod_comp_add`: \(\nu \mapsto \prod_v c_v(s_v + \nu)\) is entire.

## Proof

Both sides are meromorphic on \(U\): the products \(\prod_v c_v(s_v + \nu)\) are entire, hence
meromorphic on the whole space (`isMeromorphicOn_of_eqOn_div` with denominator \(1\)), and
products of meromorphic functions are meromorphic (`IsMeromorphicOn.mul`). On the nonempty open set
of \(\nu\) in the range of convergence with every \(s_v + \nu\) dominant, `Eis ν f` and `Eis ν f'`
are the Eisenstein series of the flat families (`isFlatBorelFamily_flatBorelFamily`), the \(c_v\)
and \(c'_v\) are the Jacquet integrals, and the two sides agree by
`kpBorelWhittakerCoefficient_mul_prod_jacquet_comm`. The identity theorem
`IsMeromorphicOn.eq_of_eqOn_isOpen` gives equality on all of \(U\).
