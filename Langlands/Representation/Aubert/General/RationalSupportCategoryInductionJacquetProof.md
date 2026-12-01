# Renard VI.7.2 and VI.7.3 on the actual rational-point families: support stability under induction after Jacquet restriction, proof

`Langlands.Aubert.General.RationalPointFamily.rationalSupportCategoryInductionJacquet`
(module `Langlands.Representation.Aubert.General.RationalSupportCategoryInductionJacquetProof`)
proves exactly
`Langlands.Aubert.General.RationalPointFamily.RationalSupportCategoryInductionJacquetStatement.{u, v}`
(module `Langlands.Representation.Aubert.General.RationalSupportCategoryTargets`).
[Statement](RationalSupportCategoryTargets.md) ·
[Abstract target](SupportCategoryStatements.md)

Source: David Renard, *Représentations des groupes réductifs p-adiques*, French
edition dated 9 July 2026, registered as
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`:
Théorème VI.7.2, printed p.182 / PDF p.188, and Proposition VI.7.3, printed
p.185 / PDF p.191. By VI.7.2 every smooth representation of `G` is the direct
sum of its components in the Bernstein blocks `M(G)_Ω`, and `M(G)` is the
product of these blocks. By VI.7.3, for a parabolic subgroup `P = MN`, the
induction `i^G_P` sends `M(M)_s` into `M(G)_{i_{MG}(s)}`, and the restriction
`r^G_P` sends `M(G)_t` into the product of the blocks `M(M)_s` over
`s ∈ i_{MG}^{-1}(t)`. Hence `i_K r_K` sends each block `M(G)_t` into itself.

`Alg({I})` is the full subcategory of smooth representations of `G` all of
whose irreducible subquotients have a cuspidal support with Levi associated to
`L_I`. The Lean predicate `IsInSupportCategory` tests each irreducible
subquotient separately, so different subquotients may have different inertial
data. Under the Bernstein decomposition `Alg({I})` corresponds to the product
of the blocks whose cuspidal Levi is associated to `L_I`. Its objects are the
smooth representations whose nonzero Bernstein components all lie in such
blocks, and such an object is the direct sum of its block components, of which
there may be several. Take for example the split torus `G_m` over `Q_3`, with
group of points `Q_3^×`. Its only standard Levi is the whole group and the
only `I` is empty. The trivial character and the character that is trivial on
`3` and given on `Z_3^×` by reduction to `F_3^×` are both cuspidal. They lie
in different inertial classes because their restrictions to `Z_3^×` differ.
Their direct sum lies in `Alg(∅)` and has two nonzero Bernstein components.
The Lean proof does not follow Renard's argument line by line; see "The proof"
below.

## What is proved

The theorem has no hypotheses of its own, and its universes `u` and `v` are
independent. For every nonarchimedean local field `k : Type u` (any
characteristic) and every connected reductive group scheme `G` over `k` (split,
quasi-split or not), every maximal split torus `i : T.toGrp ⟶ G` and every
generic cocharacter `ν`, with `RationalPoint k G.X` carrying the canonical
topology `pointTopology`, the statement keeps all of its premises:

- the topology instances `LocallyCompactSpace`, `NonarchimedeanGroup` and
  `T2Space`;
- `hStandard : StandardCocharacterStatement.{u}` and
  `hInter : StandardLeviIntersectionStatement.{u}`;
- `hRoots : HasRelativeRootSystem i`;
- the point normalizer and centralizer comparisons `hN` and `hZ`;
- closedness `hU` of every actual standard unipotent radical and `hM` of every
  actual standard Levi.

Under these premises the conclusion is
`SupportCategoryInductionJacquetTarget.{u, u, max (u + 1) v}` for
`parabolic i ν`, `levi i ν`, `unipotent i ν`, the semidirect families
`isSemidirectDecomposition_of_standardCocharacterStatement` and
`isSemidirectDecomposition_in_levi`, the association `rootAssociation i ν hN hZ`
and the simple-root enumeration
`simpleRelativeRootFintype i hRoots hi.isSplitSubtorus.1 ν`. It says the following.
Let `I` and `K` be finite sets of actual simple roots `SimpleRoot i ν`, and let
`E` be an actual smooth complex representation, with carrier in universe
`max (u + 1) v`, that lies in the actual support category `Alg({I})`
(`IsInSupportCategory`). Then `(inductionJacquetFunctor (h K) (hU K)).obj E`,
that is `i_K r_K E` built from the actual normalized induction and Jacquet
functors on the actual point subgroups, lies in the same `Alg({I})`. So every
irreducible actual subquotient of `i_K r_K E` is an actual subquotient of a
normalized induction `i_J(n · σ)` with `σ` irreducible and `IsLeviCuspidal` on
`levi i ν I` and `n` an association `I → J`.

`E` is an arbitrary smooth representation in `Alg({I})`: no finite-length,
admissibility, finite-generation, exactness, compactness, endpoint,
compact-limit or support premise is added, and no `K_0` statement replaces the
assertion. The empty simple-root set and relative rank zero are included.

## The proof

The proof is the term

```lean
rationalSupportCategoryInductionJacquetReduction.{u, v}
  rationalSupportCategoryDecomposition.{u, v}
  CuspidalSupport.rationalWholeCuspidalCategoryDecomposition.{u, max (u + 1) v}
  rationalCuspidalSupportAssociation.{u, v}
```

- `Langlands.Aubert.General.RationalPointFamily.rationalSupportCategoryInductionJacquetReduction`
  (module `Langlands.Representation.Aubert.General.SupportCategoryInductionJacquetReduction`)
  proves `RationalSupportCategoryInductionJacquetReductionStatement.{u, v}`,
  the implication from `RationalSupportCategoryDecompositionStatement.{u, v}`,
  `CuspidalSupport.RationalWholeCuspidalCategoryDecompositionStatement.{u, max (u + 1) v}`
  and `RationalCuspidalSupportAssociationStatement.{u, v}` to the target.
  [Reduction](SupportCategoryInductionJacquetReduction.md)
- `Langlands.Aubert.General.RationalPointFamily.rationalSupportCategoryDecomposition`
  (module `Langlands.Representation.Aubert.General.RationalSupportCategoryDecompositionProof`)
  proves `RationalSupportCategoryDecompositionStatement.{u, v}` with no
  hypotheses: Renard, Théorème VI.7.2, grouped by association classes. Every
  actual smooth representation is an internal direct sum of subrepresentations
  `S J ∈ Alg({J})`.
  [Decomposition proof](RationalSupportCategoryDecompositionProof.md)
- `Langlands.CuspidalSupport.rationalWholeCuspidalCategoryDecomposition`
  (module `Langlands.Representation.CuspidalSupport.RationalWholeCuspidalDecompositionProof`)
  proves `RationalWholeCuspidalCategoryDecompositionStatement.{uF, uV}` with no
  hypotheses, used here at `uF := u` and `uV := max (u + 1) v`: Renard VI.3.5,
  first decomposition of the whole smooth category into the factor whose actual
  subquotients are all cuspidal and the factor with no nonzero cuspidal actual
  subquotient.
  [VI.3.5 proof](../../CuspidalSupport/RationalWholeCuspidalDecompositionProof.md)
- `Langlands.Aubert.General.RationalPointFamily.rationalCuspidalSupportAssociation`
  (module `Langlands.Representation.Aubert.General.RationalCuspidalSupportAssociationProof`)
  proves `RationalCuspidalSupportAssociationStatement.{u, v}` with no
  hypotheses: Renard, Théorème VI.5.4 (iv) ⇒ (i). Two irreducible
  `IsLeviCuspidal` data whose normalized inductions share an irreducible actual
  subquotient are associated by one rational point `n`.
  [Association proof](RationalCuspidalSupportAssociationProof.md)

Lean accepts the application without a transport lemma; the universe
arguments are exactly those of the reduction statement. The module checks with
no errors or warnings, and its theorem uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

### Inside the reduction

The reduction is described in full in its own Markdown. In brief:

1. `rationalLeviJacquetSplitting_of_wholeDecomposition` turns the VI.3.5
   statement into `RationalLeviJacquetCuspidalRemainderSplittingStatement`:
   inside every standard Levi, every actual normalized Jacquet module splits
   literally into a cuspidal part and a part without a nonzero cuspidal
   subquotient. It uses `hasLeviCuspidalRemainderSplitting_of_wholeStatement`
   and the published relative root system `Langlands.GroupScheme.relativeRootSystem`
   of each standard Levi scheme.
2. `rationalSupportCategoryInductionJacquet_of_decomposition_splitting_and_association`
   applies the generic block theorem
   `Langlands.Aubert.General.supportCategoryInductionJacquet_of_decomposition_and_splitting`
   to the standard families. Quotient compactness
   (`BruhatTits.dynamicParabolicQuotientCompact`), unimodularity, compact
   limits, the minimal cuspidal Levi Jacquet module, Jacquet restriction in
   stages, the root-association laws, conjugation of cuspidality and
   association invariance (`rationalSupportCategoryAssociationInvariance`) come
   from published Library theorems.
3. The block argument works for every smooth `E ∈ Alg({I})`, with no
   irreducibility or finiteness. Let `F = i_K r_K E`. The decomposition writes
   `F` as an internal direct sum of `S_J ∈ Alg({J})`. A zero summand lies in
   `Alg({I})` because it has no irreducible subquotient. For a nonzero summand,
   first adjointness turns the inclusion `S_J → i_K r_K E` into a nonzero map
   `φ : r_K S_J → r_K E` of representations of `M_K`.

   The next step changes the Levi
   (`exists_cuspidal_factorization_of_jacquet_map_of_stages`). Let `Y` be the
   image of `φ`, a nonzero representation of `M_K`, so that `φ` factors as
   `r_K S_J ↠ Y ↪ r_K E`. By the minimal-index argument
   `exists_nonzero_cuspidal_leviJacquet_of_nontrivial`, there is a standard
   Levi `M_L ⊆ M_K`, with `L = leviIndex K I'` for some `I' ⊆ K`, such that the
   normalized Jacquet module `W` of `Y` along the standard parabolic subgroup
   of `M_K` with Levi `M_L` is nonzero and `IsLeviCuspidal`. This
   inside-Levi Jacquet functor `r^{M_K}_{M_L}` sends the surjection onto `Y` to
   a surjection. It sends the inclusion of `Y` to an injection, because the
   unipotent radical inside `M_K` is a limit of compact subgroups. Jacquet
   restriction in stages
   (`standardJacquetStagesIso_of_standardCocharacterStatement`) identifies
   `r^{M_K}_{M_L} ∘ r_K` with `r_L`. The two maps therefore become a surjection
   `q : r_L S_J → W` and an injection `j : W → r_L E` of representations of
   `M_L`, both nonzero.

   The splitting of `r_L E` gives a projection `p` from `r_L E` to a cuspidal
   object `C` such that `p ∘ f = 0` forces `f = 0` for every map `f` from a
   cuspidal object. Hence `p ∘ j ≠ 0`, so `p ≠ 0`. The nonzero maps
   `q : r_L S_J → W` and `p : r_L E → C` have cuspidal targets. From them,
   `exists_association_of_cuspidal_jacquet_map` and the association of
   cuspidal data give associations `J → L` (from `S_J ∈ Alg({J})`) and `I → L`
   (from `E ∈ Alg({I})`), hence `J → I`. Association invariance then places
   `S_J` in `Alg({I})`. Since the summands span `F`, `IsInSupportCategory.iSup`
   puts the top subrepresentation in `Alg({I})`, and
   `IsInSupportCategory.of_isSubquotient` concludes for `F`.

## Dependency ledger

The ledger was obtained by computing the full closure of the theorem's
constants. A breadth-first search followed every constant occurring in the
type or the value of each constant reached, including the values of theorems.
The closure has 230,104 constants; 4,674 of them come from 443 modules under
`Langlands.Representation`. The closures of the four ingredients were computed
the same way: the reduction theorem reaches 129,786 constants, the
decomposition proof 229,766, the VI.3.5 proof 224,666 and the association
proof 228,592. Below, each reached result is attributed to the ingredients
whose closures contain it.

### Geometric lemma (Renard VI.5.1)

`Langlands.Aubert.General.RationalPointFamily.exists_pointInducedJacquetGeometricFiltration`
(module `RationalInducedJacquetGeometricFiltration`) is reached through the
decomposition proof and the association proof only. Its two direct users are
`rationalCuspidalExtractionInputs_of_wholeStatement` (reached from the
decomposition proof) and `rationalCuspidalExtractionInputs_of_specialVertexInputs`
(reached from the association proof, through
`rationalCuspidalJacquetFactorExtraction`). Under the displayed rational data
it supplies an actual point Coxeter system with the root-length comparison
and `PointInducedJacquetGeometricFiltration`: for all `I`, `J` and every
smooth `σ` of `levi i ν I` (no admissibility or length condition), `r_J i_I σ`
has a finite filtration whose grades are isomorphic to the images of `σ` under
`geometricTermFunctor` at minimal double-coset representatives. Its proof
reaches the Mackey filtration by closed-subgroup orbits,
`Langlands.Geometric.closedSubgroupMackeyFiltration`, whose only direct user in
the closure is `Langlands.Aubert.General.inductionSupportOrbitIso`.
[Filtration](RationalInducedJacquetGeometricFiltration.md)
[Mackey filtration](../../Geometric/ClosedSubgroupMackeyProof.md)

The reduction theorem and the VI.3.5 proof do not reach the geometric lemma.
The rational geometric `K_0` expansion `rationalGeometricK0Expansion` is not
reached at all. The functor `geometricTermFunctor` (defined in module
`GeometricK0Target`) is reached as a definition of the geometric grades.

### Adjointness

Only first adjointness is used. `Langlands.Aubert.General.FirstAdjointness.equiv`
(module `FirstAdjointness`) is the linear equivalence between intertwiners
`A → i(σ)` and intertwiners `r(A) → σ` for the actual normalized functors of a
semidirect decomposition with closed radical `U` satisfying
`IsUnimodularModulus`, in a locally compact nonarchimedean group, with
independent group and carrier universes; it assumes neither finite length nor
admissibility. It is built from
`Langlands.Jacquet.CharacterReciprocity.evaluation`, `evaluation_translate`
and `evaluation_covariance`. Its direct users in the closure are:

- in the reduction: `supportCategoryInductionJacquet_of_decomposition_and_splitting`
  (the adjoint of the inclusion of a summand, step 3 above) and
  `exists_common_irreducible_of_jacquet_map`;
- in the decomposition proof: `CuspidalEmbedding.adjointOfJacquetMap` and
  `CuspidalEmbedding.adjointOfJacquetMap_injective` (module
  `CuspidalQuotientEmbedding`), reached through
  `exists_cuspidal_jacquet_quotient_embedding`, and
  `no_cuspidal_subquotient_of_induction_splitting`;
- in the association proof: `hom_eq_zero_of_isCuspidalFor_of_induction`,
  reached through `pointLeviStandardInductionCuspidalExclusion_of_specialVertexInputs`.

The VI.3.5 proof does not reach it. No second adjointness is reached
(`normalizedSecondAdjointness`, `leviSecondAdjointness_of_structure`; no
reached constant has `SecondAdjoint` or `secondAdjoint` in its name), and
neither are the Levi Frobenius reciprocities `leviFrobeniusReciprocity` and
`leviUnnormalizedFrobeniusReciprocity`. The other reached constants of
`Langlands` modules with "adjoint" or "Frobenius" in their names belong to
algebraic groups, buildings, integral models, linear algebra and local fields:
adjoint groups and root data, adjoint actions and their determinants,
Hermitian adjoints, and Frobenius morphisms or elements.
[First adjointness](FirstAdjointness.md)

### Classification

No classification of smooth representations is reached: no module of
`Langlands.Representation.LanglandsClassification` or
`Langlands.Representation.Character`, none of `LanglandsClassificationStatement`,
`langlandsClassificationFromInputs` and `squareIntegrableLanglandsClassification`,
and no constant whose name contains `Tempered`, `LanglandsQuotient`,
`Zelevinsky` or `Multisegment`. From
`Langlands.Representation.Classification.SupercuspidalSupport` only the generic
lemmas `SmoothRep.isSubquotient_iff_exists`,
`SmoothRep.IsSubrepresentation.isSubquotient`,
`SmoothRep.IsQuotient.isSubquotient`, `SmoothRep.IsSubquotient.of_iso_right`,
`SmoothRep.hom_hom_injective` and `SmoothRep.hom_hom_surjective` are reached.

The reached constants named "classification" all concern group structure or
fields, and none is reached by the reduction theorem; all are reached by the
decomposition, VI.3.5 and association proofs:

- `Langlands.GroupScheme.localRankOneClassification` (local split-rank-one
  absolutely almost-simple simply connected groups), for example along
  `jointSpecialCompactBasisExistence`, `bruhatTitsAvailability`,
  `groupAxiomsExistence`, `rootValuationBuildingConstruction` and
  `affineIwahoriTits` from the VI.3.5 proof;
- `Langlands.GroupScheme.absolutelyAlmostSimpleCartanClassification` and
  `Langlands.LinearAlgebra.finiteCartanClassification` (finite Cartan
  matrices);
- `Langlands.GroupScheme.splitHighestWeightClassification` (irreducible
  algebraic representations of split groups by highest weight);
- `Langlands.GroupScheme.RelativeRoot.commutativeVectorClassification`;
- the predicates `Plancherel.RenardCartan.HasSpecialCompactValuationClassification`
  and `HasSameCompactLeviClassification` on Cartan double cosets;
- a private lemma of `Langlands.GroupScheme.IntegralModel.UnramifiedModelClassification`
  (`unramifiedAffineHom`);
- Mathlib's classification of algebraically closed fields, through the private
  lemma `IsAlgClosed.ringEquiv_of_Cardinal_eq_of_charP` of
  `Mathlib.FieldTheory.IsAlgClosed.Classification`.

### Character independence

No linear independence of characters or coefficients of smooth
representations is reached: none of `coefficientLinearIndependence`,
`compactCoefficientLinearIndependence` and `finiteFamilyLinearIndependence`,
and no constant whose name contains `CharacterIndependence` or
`characterIndependence`. The character-independence theorem that is reached is
Mathlib's `linearIndependent_monoidHom` (Dedekind): for a source with
`MulOneClass` and a commutative ring `L` with `IsDomain`, the monoid
homomorphisms into `L` are linearly independent over `L` as functions. It is
reached by all four ingredients. From the reduction theorem one path is
`rationalSupportCategoryInductionJacquet_of_decomposition_splitting_and_association`,
`BruhatTits.dynamicParabolicQuotientCompact`,
`GroupScheme.dynamicFlagQuotientExistence`,
`GroupScheme.reductiveRationalPointDensity`,
`reductiveRationalPointDensity_of_domination`,
`reductiveRationalPointDensity_of_domination_of_splitting`,
`TorusDensity.dense_rationalPoints_of_isSplitTorus_baseChange`,
`TorusDensity.exists_lev_normFamily_ne_zero`,
`TorusDensity.exists_lev_conjFamily_ne_zero`, then
`linearIndependent_monoidHom`. On this path it enters through the density of
rational points (`reductiveRationalPointDensity`) behind the dynamic flag
quotient used for the compactness of `P_K \ G`. Its thirteen direct users
concern algebraic groups, Galois descent and field theory:
`linearIndependent_algHom_toLinearMap`, `linearIndependent_toLinearMap`,
`groupCohomology.Hilbert90.aux_ne_zero`,
`GroupScheme.splitTorus.eq_zero_of_evaluateUnits_eq_zero`,
`Geometry.Building.SplitTorusUnitDetection.eq_zero_of_evaluateUnits_eq_zero`,
`Algebra.HopfPointIntegralClosure.eq_zero_of_forall_evalUnits_eq_zero`,
`LinearAlgebra.GaloisFixedBasis.linearIndependent_automorphisms`,
`GroupScheme.GaloisRingCover.tensorHom_bijective`,
`GroupScheme.Descent.galoisFunctions_linearIndependent`,
`GroupScheme.exists_stabilizer_sum_ne_zero`,
`GroupScheme.TorusDensity.exists_lev_conjFamily_ne_zero`,
`BruhatTits.RationalPoints.CentralNormKernel.eq_zero_of_sum_mul_pow_eq_zero`
and `CyclicNorm.exists_weightedTrace_ne_zero`.

The ledgers of the three ingredient proofs list their structural inputs in
more detail. The scan finds named dependencies only; it cannot tell whether a
proof re-derives the content of an excluded result without naming it.
