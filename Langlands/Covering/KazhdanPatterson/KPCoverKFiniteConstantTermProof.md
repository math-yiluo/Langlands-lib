# Continued Borel expansion for a compact-finite section

`kpCoverKFiniteConstantTerm` proves
[`KPCoverKFiniteConstantTermStatement`](KPCoverKFiniteConstantTermStatement.md).
For a section \(f\in\mathcal F_0(\omega)\) finite under the lifted archimedean compact
subgroup, the formula is

\[
 C_B(\mathrm{EP}(\nu))(g)
   = \sum_{w\in S_r} [\mathrm M'(w,\nu)]_{w\nu}(g)
 \qquad \left(\nu\in D_P\cap\bigcap_w D_M(w)\right).
\]

The Eisenstein continuation \(\mathrm{EP}\) and the intertwining continuations
\(\mathrm M'(w,\cdot)\) can be any of those in the statement. In particular the formula
uses their own holomorphy domains.

## Obtaining a continuation for the fixed section

`kpCoverEisensteinInstance_of_cover` applied to `coverEisensteinTheorem` supplies
`KPCoverEisensteinInstanceStatement`. The implication
`kpCoverKFiniteConstantTermStatement_of_eisensteinInstance` uses its first clause.
The proof obtains a positive matrix embedding from the identity representation
of \(\mathrm{GL}_r\) and takes the differential data supplied by smoothness.
For these choices the first clause uses the compact finiteness of \(f\) to give
a continuation \(\Psi\) of its Eisenstein series with a local Fréchet realization.

Near each parameter \(t_0\), take the representative in a Fréchet space of functions
of uniform moderate growth. For every point \(g\) of the cover, evaluation at \(g\)
is continuous and linear (`UniformGrowthFrechetSpace.evalCLM`). Evaluating the
representative on its regular locus gives exactly \(\Psi(t)(g)\).
Thus `hasLocalMeromorphicData_of_isMeromorphicOn` gives simultaneous local
meromorphic data for the family indexed by \(g\).
`exists_isMeromorphicOn_of_local` glues these data to give one open dense domain
\(V\) for the meromorphy of all the scalar functions \(t\mapsto\Psi(t)(g)\).
The domain may depend on the embedding and on \(f\).

## Passing to the prescribed continuations

The proof uses the analytic lemmas of the [smooth reduction](KPCoverSmoothConstantTermReduction.md)
at this one section. By `eq_of_isKPEisensteinContinuation`, the two continuations
coincide on \(D_P\cap V\). The lemma `exists_uniformDenominator_of_frechet`
transfers local denominator bounds from the Fréchet realization to \(\mathrm{EP}\).
Holomorphic division (`regular_of_uniformDenominator`) gives continuity in the
group variable, rational invariance and local uniform holomorphy on \(D_P\).
Using a continuous compatible lift of the upper unipotent group,
`isMeromorphicOn_borelConstantTerm_of_locallyUniform` integrates the regularized
series over a fundamental domain with compact closure. This proves meromorphy of
the Borel constant term with domain \(D_P\).

For each \(w\), the height twist at \(w\nu\) is entire in \(\nu\). Multiplying
by the corresponding scalar evaluation of \(\mathrm M'\) and summing gives a
meromorphic function with domain \(\bigcap_w D_M(w)\). Take a regularity bound
at least as large as those for all the continuations. The parameters satisfying
this bound in the convergence chamber form a nonempty open set. There the
defining agreements and `kpBorelConstantTerm_kpEisensteinSeries_flatBorelFamily`
give the Borel expansion of Kazhdan–Patterson, Proposition II.1.2.
`IsMeromorphicOn.eq_of_eqOn_isOpen` extends it to the indicated intersection
without any restriction to \(V\).
