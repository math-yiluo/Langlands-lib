# Rational corrected graded vanishing: proof

Module `Langlands.Representation.Aubert.General.RationalCorrectedGradedVanishingProof`,
namespace `Langlands.Aubert.General.RationalPointFamily`.

The type of `rationalCorrectedGradedVanishing` is the entire proposition
`Langlands.Aubert.General.RationalPointFamily.RationalCorrectedGradedVanishingStatement.{u, v}`
of the module `Langlands.Representation.Aubert.General.RationalCorrectedFiltrationTargets`,
at independent universes `u` and `v`. The theorem has no hypotheses of its own.
It depends on the axioms `propext`, `Classical.choice` and `Quot.sound`.
[Statement](RationalCorrectedFiltrationTargets.md)
[Generic target](CorrectedFiltrationStatements.md)

## What is proved

The statement quantifies over every field `k : Type u` with `ValuativeRel`,
`TopologicalSpace` and `IsNonarchimedeanLocalField`, so positive
characteristic is included, and over every connected reductive group scheme
`G` over `Spec k`, including nonsplit and non-quasi-split groups. The group is
the literal rational-point group `RationalPoint k G.X` with its canonical
evaluation topology `pointTopology`, under the `LocallyCompactSpace`,
`NonarchimedeanGroup` and `T2Space` premises for that topology. The data are an
actual maximal split torus `i` and generic cocharacter `ν`, the literal labels
`SimpleRoot i ν` with the finite enumeration `simpleRelativeRootFintype`, and
the standard families `parabolic i ν`, `levi i ν` and `unipotent i ν`. The
displayed premises are kept unchanged:

* `hStandard` and `hInter` for the standard families and their intersections;
* `hRoots` for the relative root system;
* `hN` and `hZ` for the normalizer and centralizer comparisons;
* `hU` and `hM` for closedness of the standard unipotent radicals and Levis;
* every linear order on `SimpleRoot i ν` and `[Fintype (Weyl i)]`;
* every Coxeter matrix `CM` and Coxeter system
  `cs : ActualCoxeterSystem (torusPoints i) CM` on the actual relative Weyl
  group `N_G(T)/Z_G(T)`, with the three comparisons
  `RootLengthComparison i ν hN hZ cs`,
  `PositiveSimpleReflectionComparison i ν hN hZ cs` and
  `actualLeviWeylIdentification (torusPoints i) (levi i ν) cs`.

Empty subsets of simple roots and relative rank zero are included.

The conclusion is `CorrectedFiltration.CorrectedGradedVanishingTarget` at the
universes `.{u, u, max (u + 1) v}` for these families, with
`h = isSemidirectDecomposition_of_standardCocharacterStatement i ν hStandard hG hi hν`,
`hL = isSemidirectDecomposition_in_levi i ν hInter hG hi hν`,
`IsAssociate = rootAssociation i ν hN hZ`, `T = torusPoints i` and the given
`cs`. Written out: for every standard `I` and every smooth complex
representation `E` of the group, with carrier in universe `max (u + 1) v`, that
lies in the actual support category `IsInSupportCategory … I … E`, every `s`
and every grade `n` of the length-ordered list of the Weyl group, if the actual
support filtration step of `r_I(E_J)`, `J = S \ s`, changes from `n` to `n + 1`,
that is `step … E I s (n + 1) ≠ step … E I s n`, then for every point `m` of
the normalizer of `torusPoints i` whose class is `w⁻¹`, with `w` the `n`-th
length-ordered element, there is a standard `K ⊆ J` with
`∀ x, x ∈ levi i ν I ↔ m⁻¹ * x * m ∈ levi i ν K`. Here `r_I` is the actual
normalized Jacquet functor `jacquetFunctor`, `E_J` is the term `term … E s` of
the actual normalized complex, and `step` is the actual two-sided modified
support filtration `CorrectedFiltration.step` of the module
`CorrectedFiltration`.

No finite-length, admissibility, finite-generation, endpoint, compactness,
Coxeter, compact-limit, support, exactness or irreducibility premise is added,
and `E` is not required to be irreducible, admissible or of finite length.

## Proof

The Lean term applies a conditional reduction to a proved theorem.

```
rationalCorrectedGradedVanishingStatement_of_jacquetVanishing
  rationalSupportCategoryJacquetVanishing
```

- `rationalCorrectedGradedVanishingStatement_of_jacquetVanishing` (module
  `RationalCorrectedGradedVanishingReduction`) proves
  `RationalSupportCategoryJacquetVanishingStatement.{u, v} →
  RationalCorrectedGradedVanishingStatement.{u, v}`.
  [Reduction](RationalCorrectedGradedVanishingReduction.md)
- `rationalSupportCategoryJacquetVanishing` (module
  `RationalSupportCategoryJacquetVanishingProof`) proves
  `RationalSupportCategoryJacquetVanishingStatement.{u, v}`, Renard,
  Propositions VI.5.3 (i) and VI.7.3, on the actual families: if no standard
  `J' ⊆ K` is associated to `I` by a rational point `n` with
  `∀ x, x ∈ levi i ν J' ↔ n⁻¹ * x * n ∈ levi i ν I`, then the actual normalized
  Jacquet module along `K` of every smooth member of the support category of
  `I` is a subsingleton.
  [Jacquet vanishing](RationalSupportCategoryJacquetVanishingProof.md)

The reduction argues as follows; its Markdown gives every step with the
declarations used. Let `w` be the `n`-th length-ordered element, `J = S \ s`,
`m` a lift of `w⁻¹`, and suppose the step changes at `n`.

1. `CorrectedFiltration.minimal_of_step_succ_ne` gives that `w` is minimal in
   its double coset `W_J w W_I`.
2. If the source intersection `simpleImage cs w⁻¹ J ∩ I` is all of `I`, the
   Levi criterion `exists_correctedLevi_of_full_intersection` (module
   `RationalCorrectedLeviCriterion`) gives `K = simpleImage cs w I ∩ J ⊆ J`
   with `x ∈ levi i ν I ↔ m⁻¹ x m ∈ levi i ν K`.
3. Otherwise put `K = simpleImage cs w I ∩ J`. It has fewer elements than `I`,
   so no standard subset of `K` is associated to `I`
   (`correctedTargetIntersection_supportExclusion`), and Jacquet vanishing
   gives `r_K(E) = 0`. The orbit analysis of the modules
   `CorrectedOrbitVanishing` and `SplitKernelCoinvariantVanishing` turns this
   into zero `U_I`-coinvariants of the single orbit piece
   `c-Ind_{P_I ∩ m P_J m⁻¹}^{P_I}(E_{U_J} ∘ Ad(m⁻¹))` that the step adds, so the
   step does not change at `n`, a contradiction.

## Transitive dependencies

The account below concerns the set of constants reachable from
`rationalCorrectedGradedVanishing` by repeatedly following the constants that
occur in types and values (including proofs of theorems, constructors of
inductive types and recursor rules). This set was computed in the Lean
environment of the Library with the module above, together with the same set
for `rationalSupportCategoryJacquetVanishing`. The second set is contained in
the first, since the theorem uses it, and the difference consists of the
constants of the reduction route:

* the modules `CorrectedFiltration`, `CorrectedFiltrationStatements`,
  `CorrectedFiltrationWitnesses`, `CorrectedGradedInterface`,
  `CorrectedGradedReduction`, `CorrectedOrbitJacquet`,
  `CorrectedOrbitVanishing`, `CorrectedSupportBoundary`,
  `CorrectedSupportComparison`, `CorrectedSupportCore`,
  `CorrectedSupportOpenness`, `Complex`, `Parabolic`,
  `RationalCorrectedFiltrationTargets`,
  `RationalCorrectedGradedVanishingReduction`,
  `RationalCorrectedGradedVanishingProof`, `RationalCorrectedLeviCriterion`,
  `RationalCorrectedSupportAssembly`, `RationalCorrectedSupportComparison`,
  `RationalCorrectedSurvivingSupportTarget`, `RationalStandardComplex`,
  `RootAssociationLaws` and `StandardComplex` of
  `Langlands.Representation.Aubert.General`;
* the modules `CorrectedSupportOrbitQuotient`, `CorrectedSupportTopology`,
  `RankOrderedSupports` and `TwoSidedSupport` of
  `Langlands.Representation.Aubert`;
* `Langlands.Group.RelativeWeylAssociatedIndexing`;
* `Langlands.Representation.Geometric.OpenSupportOrbitQuotient` and
  `Langlands.Representation.Geometric.CompactSmoothComparison`;
* `Langlands.Representation.Induction.SplitKernelCoinvariantVanishing`, and
  from `Langlands.Representation.Induction.OpenAdjunction` only the two
  evaluation lemmas `Langlands.Induction.compactFunctions_ext` and
  `Langlands.Induction.eval_compactInduced`;
* lemmas of the Mathlib modules `Data.List.Pairwise`,
  `Topology.Algebra.Group.Pointwise`, `Topology.Compactness.SigmaCompact`,
  `Topology.Constructions.SumProd` and `Topology.Maps.Proper.Basic`.

So the dependencies recorded in the Markdown of
`rationalSupportCategoryJacquetVanishing`, and through it in those of the
association theorem `rationalCuspidalSupportAssociation` and of
`rationalCuspidalJacquetFactorExtraction`, are those of this theorem, together
with the additions below.
[Jacquet vanishing ledger](RationalSupportCategoryJacquetVanishingProof.md)
[Association ledger](RationalCuspidalSupportAssociationProof.md)
[Extraction ledger](RationalCuspidalJacquetFactorProof.md)

### Geometric lemma (Renard VI.5.1)

Through Jacquet vanishing, the theorem reaches the geometric lemma by the
extraction step of the association theorem, through three declarations with
different scopes:

* `exists_pointInducedJacquetGeometricFiltration` (module
  `RationalInducedJacquetGeometricFiltration`). For the rational points of a
  connected reductive group with a maximal split torus and a generic
  cocharacter, under the displayed rational structural premises (point
  normalizer and centralizer comparisons, `StandardCocharacterStatement`,
  `StandardLeviIntersectionStatement`, a relative root system, closed
  standard Levi subgroups and unipotent radicals, and a locally compact
  Hausdorff nonarchimedean point topology), it supplies an actual point
  Coxeter system with the root-length comparison. For this system, all
  standard `I`, `J` and every smooth complex representation `σ` of `M_I`, it
  gives a finite filtration of the normalized Jacquet-after-induction object
  `r_J i_I σ` of the actual standard parabolics whose grades are the
  normalized geometric terms at minimal representatives of `W_J \ W / W_I`.
* `Langlands.Geometric.closedSubgroupMackeyFiltration` (Bernstein–Zelevinsky
  1977, 5.2, with trivial localization subgroups and characters). For two
  closed subgroups `P`, `Q` of a nonarchimedean locally compact Hausdorff
  σ-compact group and a supplied finite ordering of the double cosets
  `P \ G / Q` whose initial unions are open (`OrderedDoubleCosets`), the
  support filtration of compact induction from `P`, restricted to `Q`, has the
  conjugated compact-induction functors of the orbits as its natural graded
  pieces, for all smooth complex representations of `P`.
* `Langlands.Geometric.closedOrbitSectionExtension`. In the same topological
  setting, for one orbit of `P w Q` in `P \ G` that is contained and
  relatively closed in a supplied open set `U`, every compactly induced
  section on the orbit extends to a compactly induced function supported over
  `U`, for every smooth complex representation of `P`.

None of the three has an admissibility or length condition.

The reduction route adds one single-orbit piece of the same analysis, not a
full geometric lemma: `CorrectedFiltration.stepRestriction` and its lemmas
`stepRestriction_surjective` and `stepRestriction_eq_zero_iff` (module
`CorrectedGradedReduction`). They are built from
`Langlands.Geometric.OpenOrbitSupportPair` with its `restriction`,
`restriction_surjective`, `restriction_zero_iff_lower` and `quotientIso`
(module `Geometric.OpenSupportOrbitQuotient`), and from
`OpenOrbitSupportPair.compactSmoothQuotientIso` and
`OpenOrbitSupportPair.smoothQuotientIso` (module
`Aubert.CorrectedSupportOrbitQuotient`). Their scope: closed subgroups `P`,
`Q` of a locally compact σ-compact nonarchimedean Hausdorff group, a pair of
open right-`Q`-invariant subsets of `P \ G` whose difference is the single
orbit of `P w⁻¹`, compact `P \ G`, and all smooth complex covariance
representations; restriction to the orbit is surjective with kernel the
functions supported in the lower subset. The pair used is the actual
consecutive pair of modified supports at a grade where `w` is minimal in
`W_J w W_I`, supplied by `rationalCorrectedSurvivingSupportStatement_of_prerequisites`
(module `RationalCorrectedSupportAssembly`). No reachable constant added by the
route has a name containing `Mackey`, `GeometricFiltration`, `geometricTerm`,
`GeometricTerm` or `GeometricLemma`.

### Adjointness

The route adds no adjointness theorem. From the module
`Induction.OpenAdjunction` it uses only the two evaluation lemmas named above.
Through Jacquet vanishing the theorem reaches first adjointness,
`Langlands.Aubert.General.FirstAdjointness.equiv`, for a semidirect
decomposition with closed radical satisfying `IsUnimodularModulus` in a
locally compact nonarchimedean group, with no finite-length or quotient
compactness requirement. No reachable constant has a name containing
`SecondAdjoint` or `secondAdjoint`.

### Classification

No classification of the smooth complex representations of the rational-point
group is used. No reachable constant has a name containing
`LanglandsClassification`, `LanglandsQuotient`, `Tempered` or `Zelevinsky`,
and no constant added by the route lies in a module of
`Langlands.Representation.Classification`. The reachable constants of the
namespace `Langlands` whose names contain `Classification` or
`classification` are all reachable from
`rationalSupportCategoryJacquetVanishing`. Apart from statements and auxiliary
lemmas they are:

* the structural classifications
  `Langlands.GroupScheme.localRankOneClassification`,
  `Langlands.GroupScheme.absolutelyAlmostSimpleCartanClassification`,
  `Langlands.LinearAlgebra.finiteCartanClassification` and
  `Langlands.GroupScheme.RelativeRoot.commutativeVectorClassification`;
* the two Cartan double-coset propositions
  `Langlands.Plancherel.RenardCartan.HasSameCompactLeviClassification` and
  `Langlands.Plancherel.RenardCartan.HasSpecialCompactValuationClassification`;
* `Langlands.GroupScheme.splitHighestWeightClassification`, the
  classification of irreducible finite-dimensional algebraic representations
  (matrix representations of the group scheme) by their dominant highest
  weight, for a supplied split pinning of a group scheme over an arbitrary
  field. It concerns algebraic representations of the group scheme and is
  used in the Tits-index branch of the association theorem, as recorded in
  the association ledger.

None of these classifies smooth complex representations of the rational-point
group.

### Character independence

No theorem on linear independence of characters of smooth representations is
used. The character-independence theorems reached are Mathlib's
`linearIndependent_monoidHom` (Dedekind: for a source with `MulOneClass` and a
codomain `L` that is a commutative ring with `IsDomain`, the monoid
homomorphisms into `L` are linearly independent over `L` as functions) and
its two algebra-homomorphism specializations
`linearIndependent_algHom_toLinearMap` and `linearIndependent_toLinearMap`.
These keep the integral-domain codomain: for a commutative semiring `R`, an
`R`-algebra `A` and a commutative ring `B` with `IsDomain` that is an
`R`-algebra, the `R`-algebra homomorphisms `A → B`, viewed as `R`-linear
maps, are linearly independent over `B`. All three are reached only through
Jacquet vanishing, in the algebraic-group and Galois-descent inputs of the
association theorem; their uses there are listed in the association ledger.
[Association ledger](RationalCuspidalSupportAssociationProof.md)

### Other inputs of the route

These are proved results, not premises: the Levi criterion
`exists_correctedLevi_of_full_intersection`; the support hypotheses from
`rationalCorrectedSurvivingSupportStatement_of_prerequisites`, applied to
`GroupScheme.standardParabolicPointsStatement_proof` and
`BruhatTits.dynamicParabolicQuotientCompact`; the parabolic order
`GroupScheme.standardParabolicOrder`; unimodularity and the compact-limit
property of the standard unipotent radicals
(`standardUnipotent_isUnimodular_of_standardCocharacterStatement`,
`standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement`);
compactness of `P_J \ G` (`compactSpace_leftQuotient_parabolic`); σ-compactness
(`reductiveRationalPoint_secondCountable`); and the integration bijection
`compactCoinvariantIntegralBijective` used in
`SplitKernelCoinvariantVanishing`.

## Source

Anne-Marie Aubert, Erratum to "Dualité dans le groupe de Grothendieck de la
catégorie des représentations lisses de longueur finie d'un groupe réductif
p-adique", Trans. Amer. Math. Soc. 348 (1996), 4687–4690
(`aubert-1996-duality-erratum`, SHA256
`d76b3ef9ea2310d1a3129da990c1abd6c304027e3e939a5a1f06c666978c145f`),
printed pp. 4688–4689 (the corrected proof of Theorem 3.6), with the
double-coset correction of D. Ban and C. Jantzen, "The Langlands quotient
theorem for finite central extensions of p-adic groups II: intertwining
operators and duality", Glasnik Mat. 51(71) (2016), 153–163
(`ban-jantzen-2016-duality`, SHA256
`7885375b64f6146a16d2b7807447bb913e411bf73735877aca2d62f80dd4dac4`),
Section 4, printed pp. 160–162. The Jacquet vanishing input is Renard,
Propositions VI.5.3 (i) and VI.7.3, as cited in the Markdown of
`rationalSupportCategoryJacquetVanishing`.

The Lean route follows the corrected argument for the vanishing half: a
nonzero grade forces `w` to be minimal in its double coset; when the source
intersection is full, the Levi criterion gives `K`; otherwise the grade is the
single orbit piece, whose Jacquet module vanishes because the Jacquet module of
`E` along the smaller standard Levi `M_K` vanishes. It does not use a
Grothendieck-group expansion, finite length of `E`, or Aubert's Proposition 3.2.
