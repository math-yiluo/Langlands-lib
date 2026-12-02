# Retention of the support type by the actual terminal cokernel on the rational points, proof

Module `Langlands.Representation.Aubert.General.RationalSharpSupportRetentionProof`,
namespace `Langlands.Aubert.General.RationalPointFamily`.

```lean
theorem rationalSharpSupportRetention :
    RationalSharpSupportRetentionStatement.{u, v}
```

The type of the theorem is the entire published proposition
`Langlands.Aubert.General.RationalPointFamily.RationalSharpSupportRetentionStatement.{u, v}`
of the module `Langlands.Representation.Aubert.General.RationalSharpConsequenceTargets`,
unapplied, at the independent universe parameters `u` and `v`. The theorem has
no hypotheses of its own. It uses only the axioms `propext`, `Classical.choice`
and `Quot.sound`.
[Statement](RationalSharpConsequenceTargets.md) ·
[Generic target](SharpConsequenceStatements.md)

## What is proved

The proposition quantifies over every field `k : Type u` with `Field`,
`ValuativeRel`, `TopologicalSpace` and `IsNonarchimedeanLocalField`, so
positive characteristic is included, over every connected reductive group
scheme `G` over `Spec k` (`hG`), split, quasi-split or not, over every maximal
split torus `i : T.toGrp ⟶ G` (`hi`) and every generic cocharacter `ν` (`hν`).
The group is the literal rational-point group `RationalPoint k G.X` with the
canonical evaluation topology `pointTopology`. All premises of the statement
are kept as quantified hypotheses:

- the instances `LocallyCompactSpace`, `NonarchimedeanGroup` and `T2Space` of
  `RationalPoint k G.X`;
- `hStandard : StandardCocharacterStatement.{u}`,
  `hOrder : StandardParabolicOrderStatement.{u}` and
  `hInter : StandardLeviIntersectionStatement.{u}`;
- `hRoots : HasRelativeRootSystem i`;
- the point normalizer and centralizer comparisons `hN` and `hZ`;
- closedness `hU` of every actual standard unipotent radical and `hM` of every
  actual standard Levi;
- `hUc`: every actual standard unipotent radical is a limit of compact
  subgroups;
- a linear order on the actual simple relative roots `SimpleRoot i ν`, which
  are enumerated by `simpleRelativeRootFintype i hRoots hi.isSplitSubtorus.1 ν`.

The empty simple-root set and relative rank zero are included.

The conclusion is `SharpSupportRetentionTarget.{u, u, max (u + 1) v}` for the
literal families `parabolic i ν`, `levi i ν` and `unipotent i ν`, the semidirect
decompositions `isSemidirectDecomposition_of_standardCocharacterStatement` and
`isSemidirectDecomposition_in_levi`, the modulus datum
`standardUnipotent_isUnimodular i ν hU hUc`, the monotonicity proofs
`standardParabolic_monotone` and `standardUnipotent_antitone` (built from
`hOrder`) and the association `rootAssociation i ν hN hZ`. It says: for every
finite set `I` of actual simple roots and every smooth complex representation
`E` of `RationalPoint k G.X`, with carrier in `Type (max (u + 1) v)`, that lies
in the actual support category `Alg({I})` (`IsInSupportCategory`), the actual
terminal cokernel `E# = StandardComplex.sharpObject … E I` lies again in
`Alg({I})`. Membership in `Alg({I})` is tested on every irreducible actual
subquotient separately: each must be an actual subquotient of a normalized
induction `i_J(n · σ)` with `σ` irreducible and `IsLeviCuspidal` on `levi i ν I`
and `n` an association `I → J`. `E` is an arbitrary smooth representation: no
finite-length, admissibility, finite-generation, exactness, irreducibility,
endpoint or Coxeter premise is added, and no `K_0` identity replaces the
assertion.

## The proof

The proof is the term

```lean
rationalSharpSupportRetention_of_inductionJacquet.{u, v}
  rationalSupportCategoryInductionJacquet.{u, v}
```

- `Langlands.Aubert.General.RationalPointFamily.rationalSharpSupportRetention_of_inductionJacquet`
  (module `Langlands.Representation.Aubert.General.SharpSupportRetentionReduction`)
  proves `RationalSupportCategoryInductionJacquetStatement.{u, v} →
  RationalSharpSupportRetentionStatement.{u, v}`.
  [Reduction](SharpSupportRetentionReduction.md)
- `Langlands.Aubert.General.RationalPointFamily.rationalSupportCategoryInductionJacquet`
  (module `Langlands.Representation.Aubert.General.RationalSupportCategoryInductionJacquetProof`)
  proves `RationalSupportCategoryInductionJacquetStatement.{u, v}` with no
  hypotheses (Renard, Théorème VI.7.2 and Proposition VI.7.3): for the same
  data, under the premises `hStandard`, `hInter`, `hRoots`, `hN`, `hZ`, `hU`
  and `hM`, every actual smooth complex representation of carrier universe
  `max (u + 1) v` in `Alg({I})` is sent into `Alg({I})` by the actual
  normalized composite `i_K r_K` (`inductionJacquetFunctor`) of every standard
  `K`.
  [Stability proof](RationalSupportCategoryInductionJacquetProof.md)

Lean accepts the application as written: the universe arguments of the
reduction and of the stability proof are both `.{u, v}`, so no universe is
lowered or raised and no transport lemma is needed.

### Inside the reduction

The reduction introduces every binder of the target and applies the generic
theorem `Langlands.Aubert.General.sharpSupportRetention_of_supportCategoryInductionJacquet`
at universes `u, u, max (u + 1) v`. The stability hypothesis is applied to the
same `k`, `G`, `hG`, `T`, `i`, `hi`, `ν`, `hν`, `hStandard`, `hInter`, `hRoots`,
`hN`, `hZ`, `hU` and `hM`; the premises `hOrder` and `hUc` of the target are
used only to form the target's own monotonicity proofs and modulus datum. The
generic theorem argues as follows for `E ∈ Alg({I})`:

1. Let `k = Complex.terminalDegree I = |S| - |I|`. The degree-`k` object
   `StandardComplex.degreeObject … E k` of the standard complex is the finite
   product of the representations `i_{S \ s} r_{S \ s}(E)` over the subsets `s`
   of cardinality `k`. Its coordinate projections
   `StandardComplex.degreeProjection` are jointly injective
   (`StandardComplex.degreeProjection_jointlyInjective`).
2. Each factor `i_{S \ s} r_{S \ s}(E)` lies in `Alg({I})` by the stability
   statement. `IsInSupportCategory.of_jointlyInjective` then puts the degree
   object in `Alg({I})`: by `SmoothRep.exists_isSubquotient_of_jointlyInjective`,
   every irreducible subquotient of the product is a subquotient of one factor.
   That lemma is proved by induction over finite sets of projections with
   `SmoothRep.irreducibleSubquotient_kernel_or_image`, without any finite-length
   hypothesis.
3. `E# = StandardComplex.sharpObject … E I` is by definition the terminal
   object of degree `k`, the quotient of the degree object by the boundary. Its
   canonical projection `StandardComplex.terminalProjection` is surjective
   (`Complex.terminalProjection_surjective`), so `E#` is an actual quotient of the
   degree object, and `IsInSupportCategory.of_isQuotient` (from
   `IsInSupportCategory.of_isSubquotient`) puts `E#` in `Alg({I})`.

Exactness of the complex is not used.

### Inside the stability proof

Its Markdown describes the proof in full. It applies
`rationalSupportCategoryInductionJacquetReduction` to three theorems proved
without hypotheses: the support decomposition
`rationalSupportCategoryDecomposition` (Renard VI.7.2, grouped by association
classes), the whole-category cuspidal decomposition
`Langlands.CuspidalSupport.rationalWholeCuspidalCategoryDecomposition` (Renard
VI.3.5) at carrier universe `max (u + 1) v`, and the association of cuspidal
supports `rationalCuspidalSupportAssociation` (Renard VI.5.4 (iv) ⇒ (i)). The
generic block argument
`Langlands.Aubert.General.supportCategoryInductionJacquet_of_decomposition_and_splitting`
uses first adjointness, Jacquet restriction in stages and the compactness of
`P_K \ G` from `Langlands.BruhatTits.dynamicParabolicQuotientCompact`.

## Dependency ledger

The closure of a constant below is the set of constants reached by following
every constant occurring in the type or the value of each constant reached,
theorems included, together with the constructors of inductive types. It was
computed at Library commit `2e0527582fc96225ec444421dd86ca7f88f300cc`.

- The closure of `rationalSharpSupportRetention` has 230,290 constants; 4,835
  of them come from 454 modules under `Langlands.Representation`.
- The closure of `rationalSupportCategoryInductionJacquet` has 230,112
  constants. The 178 constants reached by the new theorem and not by it are
  the theorem itself; the statement `RationalSharpSupportRetentionStatement`
  and auxiliary proofs of its module; `SharpSupportRetentionTarget`; the seven
  declarations of `SharpSupportRetentionReduction` used above, with four
  auxiliary proofs of `StandardComplex.degreeProjection`; the
  constructions of the complex and its terminal cokernel (modules under
  `Langlands.Representation`: `Aubert.General.Complex`, `Aubert.General.StandardComplex`,
  `Aubert.General.Terminal`, `Aubert.General.Parabolic`, `Aubert.SubgroupComplex`,
  `Aubert.SubgroupTransition`, `Aubert.SignedCutComplex`,
  `Aubert.ActualCutComplex`, `Jacquet.LocalizationTransition`);
  `standardParabolic_monotone`, `standardUnipotent_antitone`,
  `standardUnipotent_isUnimodular` and
  `rationalAlternatingOperatorPointTopology`;
  `SmoothRep.irreducibleSubquotient_kernel_or_image` with a private lemma of
  `Langlands.Representation.Category.ConstituentDichotomy`; and list, finset, multiset and open-subgroup
  lemmas of Lean core and Mathlib. None of these is a classification,
  character-independence, geometric-lemma or adjointness result.
- The closure of the reduction `rationalSharpSupportRetention_of_inductionJacquet`
  alone has 57,386 constants and contains none of
  `Langlands.Aubert.General.FirstAdjointness.equiv`,
  `exists_pointInducedJacquetGeometricFiltration`,
  `Langlands.Geometric.closedSubgroupMackeyFiltration` and
  `linearIndependent_monoidHom`.

All transitive uses of the four kinds of results named below therefore enter
through `rationalSupportCategoryInductionJacquet`; its Markdown records them
with their paths and scopes. The scan of the closure of the new theorem gives
the following.

### Geometric lemma

`Langlands.Aubert.General.RationalPointFamily.exists_pointInducedJacquetGeometricFiltration`
(module `RationalInducedJacquetGeometricFiltration`, Renard VI.5.1) is reached.
Its direct users in the closure are
`rationalCuspidalExtractionInputs_of_wholeStatement` and
`rationalCuspidalExtractionInputs_of_specialVertexInputs`. Under the displayed
rational data it gives an actual point Coxeter system and
`PointInducedJacquetGeometricFiltration`: for every smooth `σ` of a standard
Levi, with no admissibility or length condition, `r_J i_I σ` has a finite
filtration whose grades are the images of `σ` under `geometricTermFunctor` at
minimal double-coset representatives. Its proof reaches the Mackey filtration
`Langlands.Geometric.closedSubgroupMackeyFiltration`, whose only direct user
in the closure is `Langlands.Aubert.General.inductionSupportOrbitIso`. The
rational geometric `K_0` expansion `rationalGeometricK0Expansion` is not
reached; its module is not in the import closure of this module.

### Adjointness

Only first adjointness is reached: `Langlands.Aubert.General.FirstAdjointness.equiv`
(module `FirstAdjointness`), the linear equivalence between intertwiners
`A → i(σ)` and intertwiners `r(A) → σ` for the actual normalized functors of a
semidirect decomposition with closed unimodular radical in a locally compact
nonarchimedean group, with no finite-length or admissibility condition. It is
built from `Langlands.Jacquet.CharacterReciprocity.evaluation`,
`evaluation_translate` and `evaluation_covariance` (module
`Jacquet.ReciprocityProof`). Its direct users in the closure are
`supportCategoryInductionJacquet_of_decomposition_and_splitting`,
`exists_common_irreducible_of_jacquet_map`,
`CuspidalEmbedding.adjointOfJacquetMap`,
`CuspidalEmbedding.adjointOfJacquetMap_injective`,
`hom_eq_zero_of_isCuspidalFor_of_induction` and
`no_cuspidal_subquotient_of_induction_splitting`. No constant whose name
contains `SecondAdjoint`, `secondAdjoint` or `FrobeniusReciprocity` is reached,
and no reached constant of a `Langlands.Representation` module has "Frobenius"
in its name. In `Langlands.Representation` modules, the reached constants with
"adjoint" in their names are the declarations of `FirstAdjointness`,
`CuspidalEmbedding.adjointOfJacquetMap` and its injectivity lemma, and two
lemmas on the adjoint action of a centralizer in the module
`CentralizingUnipotentHaarDeterminant`. Elsewhere such names concern algebraic
groups and linear algebra (adjoint groups and quotients, adjoint actions, root
data, Hermitian adjoints) and Mathlib's categorical adjunctions (for example
sheafification, change of rings and monads).

### Classification

No classification of smooth representations is reached: no module of
`Langlands.Representation.LanglandsClassification` or
`Langlands.Representation.Character`, and no constant whose name contains
`LanglandsClassification`, `Tempered`, `LanglandsQuotient`, `Zelevinsky` or
`Multisegment`. The reached constants named "classification" concern group
structure only: `Langlands.LinearAlgebra.finiteCartanClassification` and the
leaf-extension lemmas of finite Cartan matrices,
`Langlands.GroupScheme.absolutelyAlmostSimpleCartanClassification`,
`Langlands.GroupScheme.localRankOneClassification`,
`Langlands.GroupScheme.splitHighestWeightClassification`,
`Langlands.GroupScheme.RelativeRoot.commutativeVectorClassification`, and the
predicates `Plancherel.RenardCartan.HasSpecialCompactValuationClassification`
and `HasSameCompactLeviClassification` on Cartan double cosets.

### Character independence

No linear independence of characters or matrix coefficients of smooth
representations is reached: none of `coefficientLinearIndependence`,
`compactCoefficientLinearIndependence`, `finiteFamilyLinearIndependence`, and
no constant whose name contains `CharacterIndependence` or
`characterIndependence`. Mathlib's `linearIndependent_monoidHom` (Dedekind: the
monoid homomorphisms into a commutative domain are linearly independent) is
reached. Its thirteen direct users concern algebraic groups, Galois descent and
field theory: `linearIndependent_algHom_toLinearMap`,
`linearIndependent_toLinearMap`, `groupCohomology.Hilbert90.aux_ne_zero`,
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

The scan finds named dependencies only; it cannot tell whether a proof
re-derives the content of an excluded result without naming it.

## Source

The support category `Alg({I})` is defined in the 1996 erratum of A.-M. Aubert
to *Dualité dans le groupe de Grothendieck de la catégorie des représentations
lisses de longueur finie d'un groupe réductif p-adique* (Trans. Amer. Math. Soc.
347 (1995)), printed p. 4687, and `E#` is formed on it in Remarques (1),
printed p. 4690. Retention of the support type is not a numbered claim of the
sources. It is the derived obligation needed to iterate `#` on `Alg({I})`. The
stability input is David Renard, *Représentations des groupes réductifs
p-adiques*, French edition dated 9 July 2026, Théorème VI.7.2 and Proposition
VI.7.3 (`renard-2026-representations-groupes-reductifs-padiques`). The statement
modules `RationalSharpConsequenceTargets`, `SharpConsequenceStatements` and
`RationalSupportCategoryTargets` give the full readings and source locations.
This module adds no new translation of a source claim.
