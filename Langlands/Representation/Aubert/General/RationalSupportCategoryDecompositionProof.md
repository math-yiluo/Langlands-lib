# Renard VI.7.2 on the actual rational-point families: the support decomposition, proof

`Langlands.Aubert.General.RationalPointFamily.rationalSupportCategoryDecomposition`
proves exactly
`Langlands.Aubert.General.RationalPointFamily.RationalSupportCategoryDecompositionStatement.{u, v}`
(module `Langlands.Representation.Aubert.General.RationalSupportCategoryTargets`).
[Statement](RationalSupportCategoryTargets.md) ·
[Abstract target](SupportCategoryStatements.md)

Source: David Renard, *Représentations des groupes réductifs p-adiques*, French
edition dated 9 July 2026, registered as
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`:
Théorème VI.7.2, printed p.182 / PDF p.188, with its proof through printed
p.185 / PDF p.191, in the coarser form grouped by association classes of
standard Levis. The Lean proof does not follow Renard's argument line by line.
It reaches the statement through the first decomposition of VI.3.5 (printed
pp.146–147 / PDF pp.152–153) and published reductions; see "The proof" below.

## What is proved

For every nonarchimedean local field `k : Type u` (any characteristic), every
connected reductive group scheme `G` over `k` (split, quasi-split or not),
every maximal split torus `i : T.toGrp ⟶ G` and every generic cocharacter `ν`,
with `RationalPoint k G.X` carrying the canonical topology `pointTopology`, the
statement's premises are the following:

- the topology instances `LocallyCompactSpace`, `NonarchimedeanGroup` and `T2Space`;
- `hStandard : StandardCocharacterStatement.{u}` and
  `hInter : StandardLeviIntersectionStatement.{u}`;
- `hRoots : HasRelativeRootSystem i`;
- the point normalizer and centralizer comparisons `hN` and `hZ`;
- closedness `hU` of every actual standard unipotent radical and `hM` of every
  actual standard Levi.

Under these premises the conclusion is `SupportCategoryDecompositionTarget.{u, u, max (u + 1) v}` for
`parabolic i ν`, `levi i ν`, `unipotent i ν`, the semidirect families
`isSemidirectDecomposition_of_standardCocharacterStatement` and
`isSemidirectDecomposition_in_levi`, the association `rootAssociation i ν hN hZ`
and the simple-root enumeration `simpleRelativeRootFintype i hRoots
hi.isSplitSubtorus.1 ν`. It says the following. Let `E` be an actual smooth complex representation
whose carrier lies in universe `max (u + 1) v`. Then there are subrepresentations `S I`, indexed by the finite
sets `I` of actual simple roots `SimpleRoot i ν`, such that each
`SmoothRep.subrepresentation E (S I)` lies in the actual support category
`Alg({I})` (`IsInSupportCategory`), and the submodules `(S I).toSubmodule` form
an internal direct sum (`DirectSum.IsInternal`) in `E`. Summands may be zero,
and uniqueness is not asserted. The empty simple-root set and relative rank
zero are included. The universes `u` and `v` are independent, and the theorem has no
parameters beyond the proposition. No finite-length, admissibility,
finite-generation, exactness, compactness, endpoint or compact-limit hypothesis
is added.

## The proof

The proof is the term

```lean
rationalSupportCategoryDecomposition_of_wholeStatement.{u, v}
  CuspidalSupport.rationalWholeCuspidalCategoryDecomposition.{u, max (u + 1) v}
```

- `Langlands.Aubert.General.RationalPointFamily.rationalSupportCategoryDecomposition_of_wholeStatement`
  (module `Langlands.Representation.Aubert.General.RationalSupportCategoryDecompositionFromWhole`)
  proves `RationalSupportCategoryDecompositionStatement.{u, v}` from the single
  hypothesis
  `CuspidalSupport.RationalWholeCuspidalCategoryDecompositionStatement.{u, max (u + 1) v}`.
  [Reduction](RationalSupportCategoryDecompositionFromWhole.md)
- `Langlands.CuspidalSupport.rationalWholeCuspidalCategoryDecomposition`
  (module `Langlands.Representation.CuspidalSupport.RationalWholeCuspidalDecompositionProof`)
  proves `RationalWholeCuspidalCategoryDecompositionStatement.{uF, uV}` at
  independent universes with no hypotheses. It is used here at `uF := u` and
  `uV := max (u + 1) v`. This is the first decomposition of Renard VI.3.5: the whole smooth
  category splits into the factor whose actual subquotients are all cuspidal
  and the factor with no nonzero cuspidal actual subquotient.
  [VI.3.5 proof](../../CuspidalSupport/RationalWholeCuspidalDecompositionProof.md)

Lean accepts the application without a transport lemma. The module checks with
no errors or warnings. Its theorem uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

Inside the reduction, `rationalSupportCategoryDecomposition_of_inducedCuspidal`
(module `RationalSupportCategoryDecompositionReduction`) takes three inputs.
Each comes from VI.3.5 by a published reduction:

1. the cuspidal induced embedding: `rationalCuspidalInducedEmbedding_of_wholeStatement`;
2. the support of induced cuspidal objects:
   `rationalInducedCuspidalSupportCategory_of_wholeStatement`;
3. the association of cuspidal data: `rationalCuspidalSupportAssociation_of_cuspidalJacquetFactorExtraction`
   applied to `rationalCuspidalJacquetFactorExtraction_of_inputs` and
   `rationalCuspidalExtractionInputs_of_wholeStatement`.

It then groups the components by the association class of the cuspidal
Levi, using the proved association invariance
`rationalSupportCategoryAssociationInvariance`.

## Dependency ledger

The ledger was obtained by computing the full closure of the theorem's
constants. A breadth-first search followed every constant that occurs in the
type or the value of each constant reached, including the values of theorems.
The closure has 229,767 constants. 4,423 of them come from 427 modules under
`Langlands.Representation`. The representation-theoretic results it reaches
are the following:

- **Geometric lemma (Renard VI.5.1).**
  `Langlands.Aubert.General.RationalPointFamily.exists_pointInducedJacquetGeometricFiltration`
  (module `RationalInducedJacquetGeometricFiltration`) is reached through
  `rationalCuspidalExtractionInputs_of_wholeStatement`. It gives the actual
  filtration of `r_J i_I σ` with geometric grades for an arbitrary smooth `σ`,
  under the displayed rational data only. The closure also reaches the Mackey
  filtration by closed-subgroup orbits,
  `Langlands.Geometric.closedSubgroupMackeyFiltration`, and the geometric term
  functor `geometricTermFunctor`.
- **First adjointness (Frobenius reciprocity).**
  `Langlands.Aubert.General.FirstAdjointness.equiv` (module `FirstAdjointness`)
  identifies intertwiners `A → i(σ)` with intertwiners `r(A) → σ` for the
  actual normalized functors. It assumes neither finite length nor
  admissibility, and it is built from `Langlands.Jacquet.CharacterReciprocity.evaluation`,
  `evaluation_translate` and `evaluation_covariance`. It is reached through
  `CuspidalEmbedding.adjointOfJacquetMap` and `adjointOfJacquetMap_injective`
  (module `CuspidalQuotientEmbedding`) in
  `exists_cuspidal_jacquet_quotient_embedding`. That proof sits inside the
  induced-cuspidal support reduction.
- **VI.2.1 and condition (KF).** These enter through the VI.3.5 proof:
  `rationalNormKernelFixedLevelFiniteness`,
  `rationalCuspidalCompactRestriction` and `rationalCompactRestrictionCuspidal`.
- **Admissibility.** It appears only as the definition `Langlands.IsAdmissible`
  and internal lemmas about it. These are
  `CompactSplitting.isAdmissible_of_compactCoefficients`,
  `isAdmissible_smoothContragredient_of_compact_cofinal`,
  `isAdmissible_iff_of_cofinal` and `admissibleSchur_scalarEndomorphism`.
  None of them is a premise of the theorem.

The closure does not reach any of the following:

- the Langlands classification (`LanglandsClassificationStatement`,
  `langlandsClassificationFromInputs`, `squareIntegrableLanglandsClassification`);
- character or coefficient linear independence (`coefficientLinearIndependence`,
  `compactCoefficientLinearIndependence`, `finiteFamilyLinearIndependence`; no
  constant of a `Langlands.Representation` module has "independ" in its name);
- second adjointness (`normalizedSecondAdjointness`,
  `leviSecondAdjointness_of_structure`; no Bernstein-centre constant);
- the Levi Frobenius reciprocities `leviFrobeniusReciprocity` and
  `leviUnnormalizedFrobeniusReciprocity`;
- the rational geometric K0 expansion `rationalGeometricK0Expansion`.

The closure does reach constants named "classification", all of them about
group structure. They concern finite Cartan matrices
(`LinearAlgebra.finiteCartanClassification`), local rank-one groups
(`GroupScheme.localRankOneClassification`), split highest weights and
commutative vector subgroups. Two are predicates on the valuations of Cartan
double cosets (`Plancherel.RenardCartan.HasSpecialCompactValuationClassification`
and `HasSameCompactLeviClassification`). None of them is a classification of
representations.

The scan finds named dependencies only. It cannot tell whether a proof
re-derives the content of an excluded result without naming it.
