# Proof of the dimension formula for Whittaker functionals on a genuine principal series

The theorem `Langlands.KazhdanPatterson.kpWhittakerDimension` proves
`KPWhittakerDimensionStatement.{u}` (module
`Langlands.Covering.KazhdanPatterson.KPWhittakerDimensionStatement`).
The Library statement generalizes Lemma I.3.2 of Kazhdan and Patterson,
*Metaplectic forms*, printed p. 75 (PDF p. 42). The paper treats its
covers \(\widetilde G^{(c)}\) over fields with \(\#\mu_n(F)=n\)
(§0.1, printed p. 38). The Library statement allows any normalized
central two-cocycle `σ` on \(\mathrm{GL}_{r+1}(F)\) with values in
\(\mu_n(F)\), an open local splitting `D` and \((n:F)\ne0\), where
\(F\) is a nonarchimedean local field. For a faithful coefficient
character `ε`, a continuous nontrivial unitary additive character `ψ`,
a maximal commutative subgroup \(\Omega\) of the torus preimage
\(\widetilde H\) and a continuous character `ω` of \(\Omega\) agreeing
with `ε` on the coefficients, the theorem proves that \(\Omega\) has
finite index in \(\widetilde H\) and that the Whittaker functionals on
`kpGenuinePrincipalSeries σ D hn ε Ω _ ω hω` have dimension `Ω.index`.

As in the source, the proof computes the twisted coinvariants of the
principal series by the Bruhat filtration (Bernstein and Zelevinsky,
*Induced representations of reductive p-adic groups I*, Theorem 5.2,
cited by Kazhdan and Patterson): only the open cell contributes, and it
contributes the inducing representation of the torus. It uses the
modules `Langlands.Covering.KazhdanPatterson.KPTorusInductionRank`
(dimension of the torus representation),
`Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesGeometry`
(topology and double cosets of the cover) and
`Langlands.Representation.Whittaker.CompactOpenLocalization`
(compact localization).

## A Mackey computation with one surviving cell

`smoothInducedSurvivingOrbitEquiv` applies to a nonarchimedean,
locally compact, Hausdorff, sigma-compact group \(G\). Let \(P,U\) be
closed subgroups with \(P\backslash G\) compact. Compact open subgroups
of \(U\) form a basis at the identity (`hBasis`), and each element of
\(U\) lies in one (`hCover`). Every compact subset of \(U\) lies in a
single compact subgroup of \(U\) (`hlim : IsLimitOfCompactSubgroups ⊤`,
as in Bernstein and Zelevinsky §1.9(a), printed p. 445).

Let \(\theta\) be a smooth complex character of \(U\) and \(\rho\) a smooth
representation of \(P\) on a complex vector space \(V\). The construction takes
an ordering `s : OrderedDoubleCosets P U m` of the finitely many double cosets
with open initial unions and a selected index \(j\). For each \(i\ne j\),
`hvanish` supplies an element \(x\) of the stabilizer
`orbitStabilizer P U (s.representative i)` that acts trivially
through \(\rho\) after `stabilizerToInducing` and satisfies
\(\theta(x)\ne1\).

Let \(A\) be \(\rho\) as a smooth representation and consider the
restriction to \(U\) of the compact induction of \(A\), with the support
filtration of `s` (`OrderedDoubleCosets.supportFiltration`). For a cell
with representative \(w\), `supportGradedOrbitIsoOfExtension` identifies
the graded piece with compact induction from `orbitStabilizer P U w`
to \(U\) of the pullback of \(\rho\) along
`stabilizerToInducing P U w`. The pullback sends \(x\) to
\(\rho(w^{-1}xw)\).
`Whittaker.compactLocalization_of_compactOpenSubgroups` uses `hBasis`
and `hCover` to identify the piece's \(\theta\)-coinvariants with those
of the pullback for the restricted character. For \(i\ne j\) these
vanish by `subsingleton_of_trivial_action` and `hvanish`. Since
\(\theta\) has open kernel, it is locally constant
(`isLocallyConstant_of_isOpen_ker`).
`Jacquet.Localization.localizedSurvivingGradedEquiv` uses compact containment
(`hlim`) and local constancy for exactness of twisted coinvariants and
identifies the \(\theta\)-coinvariants of the whole representation with
those of the \(j\)-th piece. Since \(P\backslash G\) is compact,
`rawRestrictedCompactSmoothIso` identifies the restricted compact
induction with the restriction of the smooth induction, and
`representationEquiv` and `restrictionEquiv` (module
`Langlands.Representation.Jacquet.LocalizationTransport`) transport the
coinvariants.

The resulting `SmoothInducedOrbitLocalization` contains this linear
equivalence and the lifting property `lift_compact`. For a compactly
induced function \(g\) on the selected orbit, orbit restriction
surjectivity gives a lift \(f\) in the upper support step. Evaluating the
restriction gives \(g(q)=f(w^{-1}q)\) for \(q\in U\). The formula for
`localizedSurvivingGradedEquiv` on that step computes the class of \(f\)
as the class of its graded projection. The graded orbit comparison
sends this projection to \(g\), so the linear equivalence takes the
class of \(f\) to the class of \(g\).

`coinvariants_smoothInduced_of_openCell` adds the hypothesis that the
selected stabilizer is trivial (`hopen`). Compact localization on the
selected piece gives the character coinvariants of the stabilizer
representation. Its character relations vanish by
`relations_top_eq_bot_of_subsingleton`, so these coinvariants are \(V\).

`trivialRadicalCharacter_covariance_apply_of_mem` records that for a
closed decomposition \(P=MU\), elements of \(U\) act trivially through
the normalized inducing representation
`(trivialRadicalCharacter T).covariance T.halfModulus ρ`.

## The principal series of the cover

`kpBorelInducing σ D hn ε τ` is that inducing representation of the
lifted Borel `kpBorel σ`, for the triple `kpParabolicTriple σ D hn
(BlockShape.singletons (r + 1))` and a smooth representation \(\tau\) of
the torus preimage that is genuine for the fixed coefficient character `ε`.
By `kpNormalizedInduction_representation`, the representation of the genuine
normalized induction of \(\tau\) is `Induction.smoothInduced (kpBorel σ)`
of `kpBorelInducing σ D hn ε τ`.
`kpBorelInducing_apply_of_mem` (the lifted unipotent group acts
trivially) and `isSmooth_kpBorelInducing` (from
`isSmooth_trivialRadicalCharacter_covariance`) follow.

`kpNonOpenCell` turns `kpNonOpenWitness` into the hypothesis
`hvanish` for the cell of a lifted minimal permutation \(v\) other than
the open one: the element \(x\) lies in the stabilizer because
\(\widetilde N\subseteq\widetilde B\), and it acts trivially because its
conjugate lies in \(\widetilde N\).

`kpWhittakerCoinvariants_of_ordering` applies
`coinvariants_smoothInduced_of_openCell` to \(P=\widetilde B\),
\(U=\widetilde N\) (`kpWhittakerSubgroup σ D hn`), the character
`kpWhittakerCharacter σ D hn ψ`, \(\rho=\) `kpBorelInducing σ D hn ε τ`,
and an ordering whose representatives are the lifted minimal
permutations, with \(j\) the index of the inverse block-reversal
permutation. The hypotheses come from `KPPrincipalSeriesGeometry`:
closedness from the triple, compactness of
\(\widetilde B\backslash\widetilde G\) (`kpCompactSpace_leftQuotient`),
the compact open basis and cover of \(\widetilde N\), compact containment
(`kpWhittakerSubgroup_isLimitOfCompactSubgroups`), open kernel of the
character, `kpNonOpenCell` for \(i\ne j\) and `kpOpenStabilizer_eq_one`
for \(j\). `kpWhittakerCoinvariants` obtains the ordering from
`kpOrbitOrdering`. For a smooth representation \(\tau\) of the torus
preimage that is genuine for `ε`, the
\((\widetilde N,\theta)\)-coinvariants of its principal series are
linearly isomorphic to the space of \(\tau\).

## The dimension

In `kpWhittakerDimension`, finite index is
`finiteIndex_of_isMaximalCommutative`. For
\(\tau=\) `genuineTorusInduction σ D ε Ω _ ω hω`,
`rank_smoothFunctions_of_isMaximalCommutative` gives
\(\dim\tau=[\widetilde H:\Omega]\), finite. The space
`kpWhittakerFunctionals σ D hn ψ` of the principal series is, by
definition, `Whittaker.functionals` of the smooth induction of
`kpBorelInducing σ D hn ε τ`;
`Whittaker.functionalsLocalizationDualEquiv` identifies it with the
algebraic dual of the \((\widetilde N,\theta)\)-coinvariants, hence
with the dual of the space of \(\tau\) by `kpWhittakerCoinvariants`.
The dual of a finite-dimensional space has the same dimension
(`Module.dual_rank_eq`), which is `Ω.index`.
