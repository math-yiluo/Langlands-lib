# Full smooth Jacquet vanishing outside the actual support: proof

Module `Langlands.Representation.Aubert.General.RationalSupportCategoryJacquetVanishingProof`,
namespace `Langlands.Aubert.General.RationalPointFamily`.

The type of `rationalSupportCategoryJacquetVanishing` is the entire proposition
`Langlands.Aubert.General.RationalPointFamily.RationalSupportCategoryJacquetVanishingStatement.{u, v}`
of the module `Langlands.Representation.Aubert.General.RationalSupportCategoryTargets`,
at independent universes `u` and `v`. The theorem has no hypotheses of its own.
It depends on the axioms `propext`, `Classical.choice` and `Quot.sound`.
[Statement](RationalSupportCategoryTargets.md)
[Generic target](SupportCategoryStatements.md)

## What is proved

The statement quantifies over every field `k : Type u` with `ValuativeRel`,
`TopologicalSpace` and `IsNonarchimedeanLocalField`, so positive
characteristic is included, and over every connected reductive group scheme
`G` over `Spec k`, including nonsplit and non-quasi-split groups. The group is
the literal rational-point group `RationalPoint k G.X` with its canonical
evaluation topology `pointTopology`, under the `LocallyCompactSpace`,
`NonarchimedeanGroup` and `T2Space` premises for that topology. The data are an
actual maximal split torus `i` and generic cocharacter `ν`, with the literal
labels `SimpleRoot i ν`, the finite enumeration `simpleRelativeRootFintype`,
and the standard families `parabolic i ν`, `levi i ν` and `unipotent i ν`.
The displayed premises are kept unchanged:

* `hStandard` and `hInter` for the standard families and their intersections;
* `hRoots` for the relative root system;
* `hN` and `hZ` for the normalizer and centralizer comparisons;
* `hU` and `hM` for closedness of the standard unipotent radicals and Levis.

Empty subsets of simple roots and relative rank zero are included.

For standard indices `I` and `K`, the hypothesis is exactly the one of
`SupportCategoryJacquetVanishingTarget`: for every `J ⊆ K` and every rational
point `n` with `rootAssociation i ν hN hZ I J n`, the equivalence
`∀ x, x ∈ levi i ν J ↔ n⁻¹ * x * n ∈ levi i ν I` fails. The conclusion is
that for every smooth complex representation `E` of the group, with carrier
in universe `max (u + 1) v`, that lies in the actual support category
`IsInSupportCategory … (rootAssociation i ν hN hZ) I …`, the actual normalized
Jacquet module `(jacquetFunctor (dec K) (hU K)).obj E` is a subsingleton. Here
`dec` is `isSemidirectDecomposition_of_standardCocharacterStatement i ν
hStandard hG hi hν`. No finite-length, admissibility, finite-generation,
exactness, compactness, endpoint or compact-limit premise is added, and `E`
is not required to be irreducible or of finite length.

## Proof

The Lean term applies a published conditional assembly to two published
unconditional theorems.

```
rationalSupportCategoryJacquetVanishing_of_dynamicCompact_and_association
  Langlands.BruhatTits.dynamicParabolicQuotientCompact
  rationalCuspidalSupportAssociation
```

- `rationalSupportCategoryJacquetVanishing_of_dynamicCompact_and_association`
  (module `RationalJacquetVanishingFromDynamicCompactness`) proves
  `BruhatTits.DynamicParabolicQuotientCompactStatement.{u} →
  RationalCuspidalSupportAssociationStatement.{u, v} →
  RationalSupportCategoryJacquetVanishingStatement.{u, v}`.
  [Assembly](RationalJacquetVanishingFromDynamicCompactness.md)
- `Langlands.BruhatTits.dynamicParabolicQuotientCompact` (module
  `Langlands.BruhatTits.Parabolic.QuotientCompactProof`) proves
  `DynamicParabolicQuotientCompactStatement.{u}`: for every nonarchimedean
  local field, connected reductive group and rational cocharacter, both coset
  spaces of the rational points of the dynamic parabolic are compact in the
  quotient topologies of the canonical rational-point topology.
  [Compactness](../../../BruhatTits/Parabolic/QuotientCompactProof.md)
- `rationalCuspidalSupportAssociation` (module
  `RationalCuspidalSupportAssociationProof`) proves
  `RationalCuspidalSupportAssociationStatement.{u, v}`, Renard, Théorème
  VI.5.4, (iv) ⇒ (i), on the actual families: an irreducible common
  subquotient of the normalized inductions of two irreducible
  `IsLeviCuspidal` data `(I, σ)` and `(I', σ')` yields one rational point `n`
  with `rootAssociation i ν hN hZ I I' n`, the membership equivalence
  `hn : ∀ x, x ∈ levi i ν I' ↔ n⁻¹ * x * n ∈ levi i ν I`, and
  `σ' ≅ (conjugationFunctor n hn).obj σ`.
  [Association](RationalCuspidalSupportAssociationProof.md)

The assembly argues as follows, for given `I`, `K`, hypothesis `hno` and
support-category member `E`.

1. It introduces the binders of the target, installs `pointTopology` and the
   finite simple-root instance, and takes the affine instance from connected
   reductivity and the monomorphism instance from the maximal split torus.
2. Suppose the Jacquet module of `E` at `K` is not a subsingleton; it is then
   nontrivial. `dynamicAssociatedSubsetOfNonzeroJacquet` returns a pair
   `(J, n)` with `J ⊆ K`, `rootAssociation i ν hN hZ I J n` and
   `∀ x, x ∈ levi i ν J ↔ n⁻¹ * x * n ∈ levi i ν I`, all for the same `n`.
   `hno J n hJK hIJ hn` is the contradiction.

The pair of step 2 comes from `rationalAssociatedSubsetOfNonzeroJacquet`
(module `RationalJacquetSupportVanishingReduction`), which specializes the
generic construction `Langlands.Aubert.General.associatedSubsetOfNonzeroJacquet`
(module `JacquetSupportVanishingReduction`). Its inputs are discharged thus.

* Compactness of every ambient quotient `P_K \ G`:
  `compactSpace_leftQuotient_parabolic` applied to
  `dynamicParabolicQuotientCompact` and `hStandard`.
* Compactness of every inside-Levi quotient `(P_J ∩ M_K) \ M_K`:
  `compactSpace_leftQuotient_in_levi_of_dynamic` (module
  `RationalLeviQuotientCompactness`), from the same two inputs and `hInter`.
* Unimodularity of the standard unipotent radicals:
  `standardUnipotent_isUnimodular_of_standardCocharacterStatement` (module
  `RationalUnipotentRegularity`).
* Cuspidal presentation of an irreducible subquotient `π` of `i_K(τ)`:
  `exists_induced_cuspidal_presentation_of_leviCompact`. It embeds `τ` into a
  normalized induction, inside `M_K`, of an irreducible `IsLeviCuspidal` `σ`
  on a standard Levi `M_J`, `J ⊆ K`, by `exists_cuspidal_embedding_in_levi`
  (module `RationalLeviCuspidalEmbedding`). It then moves `π` into `i_J(σ)` by
  exactness of normalized induction, induction in stages and transitivity of
  subquotients (`standardInduction_stages_subquotient_transitive_of_standardData`,
  module `RationalSupportInduction`).
* Association: `rationalCuspidalSupportAssociation`, specialized to the field,
  group, torus, cocharacter and premises at hand.
* Transport of `IsLeviCuspidal` along a representative:
  `isLeviCuspidal_conjugation` (module `RationalSupportAssociationInvariance`).
* Composition of representatives: `rootAssociation_mul` (module
  `RootAssociationComposition`), and `conjugationMembership_mul` for the
  membership equivalences at the product.

The generic construction starts from the nontrivial Jacquet module of `E`.
`JacquetCommonConstituent.of_nontrivial_jacquet` takes a cyclic
subrepresentation `A` of `E` with nonzero Jacquet module, an irreducible
quotient `τ` of the finitely generated Jacquet module of `A`, and the
first-adjointness map `A ⟶ i_K(τ)`. An irreducible subquotient `π` of its
nonzero image is a subquotient of both `E` and `i_K(τ)`. The
presentation input puts `π` in `i_J(σ')` with `σ'` cuspidal and `J ⊆ K`.
Membership of `E` in the support category puts `π` in `i_L(Ad(n)(σ))` with
`n` associating `I` to `L`. Association of the two presentations gives
`m` associating `L` to `J`, and the product `m * n` is the representative
returned. The whole argument works with actual smooth modules and actual
subquotients. It uses no Grothendieck group and no finite length of `E`.

## Transitive dependencies

The account below concerns the set of constants reachable from
`rationalSupportCategoryJacquetVanishing` by repeatedly following the
constants that occur in types and values (including proofs of theorems,
constructors of inductive types and recursor rules). This set was computed
in the Lean environment of the Library with the module above. Two facts
organize it.

* Every constant reachable from `Langlands.BruhatTits.dynamicParabolicQuotientCompact`
  is already reachable from `rationalCuspidalSupportAssociation`.
* The constants reachable from the theorem but not from
  `rationalCuspidalSupportAssociation` lie in the assembly route above: the
  modules `RationalJacquetVanishingFromDynamicCompactness`,
  `RationalJacquetSupportVanishingReduction`, `JacquetSupportVanishingReduction`,
  `JacquetCommonConstituent`, `JacquetFiniteGeneration`,
  `CuspidalQuotientEmbedding`, `RationalCuspidalEmbeddingProof`,
  `RationalLeviCuspidalEmbedding`, `RationalLeviCuspidalJacquet`,
  `RationalLeviQuotientCompactness`, `RationalSupportInduction`,
  `InductionStages`, `RationalInductionStages`, `RationalInductionStagesGeometry`,
  `RationalJacquetStages`, `RationalHaarModulus`, `RationalUnipotentRegularity`,
  `RationalSupportAssociationInvariance`, `RationalSupportAssociationStructure`,
  `RationalRootAssociationLeviTransport`, `RootAssociationLaws`,
  `RestrictedLeviTopology`, `SemidirectRestriction`, `AlternatingOperator`,
  `Parabolic`, `SupportCategory`, `SupportCategoryStatements` and
  `RationalSupportCategoryTargets` of `Langlands.Representation.Aubert.General`;
  `Langlands.GroupScheme.Rational.NestedStandardTransport`; the modules
  `Category.Contragredient`, `Category.Subquotients`,
  `Classification.SupercuspidalSupport`, `Induction.CompactQuotientProof`,
  `Induction.Equivalences`, `Induction.SmoothSplitQuotient`,
  `Induction.SmoothTransitivity`, `Jacquet.Localization`,
  `Parabolic.InductionExactnessProof` and
  `Smooth.RenardIrreducibleExistenceProof` of `Langlands.Representation`; and
  two Mathlib lemmas, `Subgroup.subgroupOf_mono` and
  `Representation.IsIrreducible.injective_or_eq_zero`.

So the dependencies of the association theorem, recorded in detail in its
Markdown and in that of `rationalCuspidalJacquetFactorExtraction`, are those
of this theorem, together with the additions below.
[Association ledger](RationalCuspidalSupportAssociationProof.md)
[Extraction ledger](RationalCuspidalJacquetFactorProof.md)

### Geometric lemma (Renard VI.5.1)

The geometric lemma enters only through the association theorem, by its
extraction step: `exists_pointInducedJacquetGeometricFiltration` and the
natural Mackey support filtration
`Langlands.Geometric.closedSubgroupMackeyFiltration` (Bernstein–Zelevinsky
1977, 5.2), with `Langlands.Geometric.closedOrbitSectionExtension`. Its scope
is two closed subgroups `P`, `Q` of a nonarchimedean locally compact Hausdorff
sigma-compact group with a supplied finite ordering of the `(P, Q)`-double
cosets whose initial unions are open, for all smooth complex representations
of `P`, with no admissibility or length condition. None of the constants
added by the assembly route has a name containing `Mackey`,
`GeometricFiltration`, `geometricTerm`, `GeometricTerm` or `GeometricLemma`.
[Mackey filtration](../../Geometric/ClosedSubgroupMackeyProof.md)

### Adjointness

Only first adjointness is used:
`Langlands.Aubert.General.FirstAdjointness.equiv`, which identifies
intertwiners from a smooth representation of the ambient group into a
normalized induction with intertwiners from the normalized Jacquet module.
Its scope is a semidirect decomposition with closed radical satisfying
`IsUnimodularModulus` in a locally compact nonarchimedean group, with
independent group and carrier universes; it requires neither finite length
nor quotient compactness. Its maps are built from
`Langlands.Jacquet.CharacterReciprocity.evaluation`. It is reached through
the association theorem, and in addition directly by the assembly route:

* `CuspidalEmbedding.adjointOfJacquetMap` and its injectivity lemma (module
  `CuspidalQuotientEmbedding`) turn a surjection from the Jacquet module onto
  an irreducible representation into an embedding into the induction. They
  are used by `CuspidalEmbedding.exists_irreducible_quotient_embedding`, which
  `exists_cuspidal_embedding_in_levi` uses for the inside-Levi cuspidal
  embedding.
* `JacquetCommonConstituent.of_nontrivial_jacquet` uses it to turn a
  surjection from the Jacquet module of a finitely generated subrepresentation
  `A` of `E` onto an irreducible `τ` into a nonzero map `A ⟶ i_K(τ)`; the
  common constituent `π` is an irreducible subquotient of its image.

The unipotent unimodularity is supplied by
`standardUnipotent_isUnimodular_of_standardCocharacterStatement`. No second
adjointness theorem is used: no reachable constant has a name containing
`SecondAdjoint` or `secondAdjoint`.
[First adjointness](FirstAdjointness.md)

### Finiteness, exactness and irreducible quotients

These are proved results used along the assembly route, not premises.

* `JacquetFiniteGeneration.finite_of_compactQuotient`: under
  `CompactSpace (Induction.LeftQuotient P)`, the normalized Jacquet module of a
  finitely generated smooth representation is finitely generated. The
  compactness comes from `dynamicParabolicQuotientCompact` as above. It is
  used by `of_nontrivial_jacquet` and by `exists_irreducible_quotient_embedding`.
* `JacquetCommonConstituent.exists_finite_subrepresentation` (a cyclic
  subrepresentation with nonzero Jacquet module),
  `JacquetCommonConstituent.exists_irreducible_quotient_of_moduleFinite` and
  `CuspidalEmbedding.exists_irreducible_quotient_of_finite` (irreducible
  quotients of finitely generated modules, by coatomicity), and
  `SmoothRep.RenardIrreducibleExistence.exists_irreducible_subquotient`
  (an irreducible subquotient of every nonzero smooth representation).
* `normalizedInductionFunctor_map_isShortExact` (module `AlternatingOperator`),
  from `Langlands.Induction.smoothInducedMap_range_eq_ker`: exactness of
  normalized induction, used by
  `standardInduction_mapsShortExact_of_standardData`.
* `normalizedInductionStagesIso` (module `InductionStages`), from
  `Langlands.Induction.smoothStagesEquiv`: normalized induction in stages,
  used by `standardInductionStagesIso`.
* Exactness of the Jacquet functor, `jacquetFunctor_map_isShortExact`, is
  reached only through the association theorem.

### Classification

No classification of smooth representations of the reductive group is used.
No reachable constant has a name containing `LanglandsClassification`,
`LanglandsQuotient`, `Tempered` or `Zelevinsky`. The constants of the
Library's namespace `Langlands` reachable from the theorem whose names contain
`Classification` or `classification` are all reachable from the association
theorem. Apart from statements and auxiliary lemmas, they are the structural
classifications behind its extraction step, recorded in the two ledgers above
(`Langlands.GroupScheme.localRankOneClassification`,
`Langlands.GroupScheme.absolutelyAlmostSimpleCartanClassification`,
`Langlands.LinearAlgebra.finiteCartanClassification`,
`Langlands.GroupScheme.splitHighestWeightClassification` and
`Langlands.GroupScheme.RelativeRoot.commutativeVectorClassification`), and
two propositions on Cartan double cosets,
`Langlands.Plancherel.RenardCartan.HasSameCompactLeviClassification` and
`Langlands.Plancherel.RenardCartan.HasSpecialCompactValuationClassification`,
which say when two dominant elements give the same compact double coset.
None of these concerns representations of the reductive group. The field classification
`IsAlgClosed.ringEquiv_of_equiv_of_char_eq` of Mathlib is reached through the
Ax–Grothendieck theorems, also only through the association theorem.

From `Langlands.Representation.Classification.SupercuspidalSupport` the
assembly route adds only the generic lemmas
`SmoothRep.IsQuotient.isSubquotient` and
`SmoothRep.IsSubrepresentation.isSubquotient`.

### Character independence

No theorem on linear independence of characters of smooth representations
is used. The character-independence theorem that is reached is Mathlib's
`linearIndependent_monoidHom` (Dedekind: monoid homomorphisms from a
`MulOneClass` into a commutative domain are linearly independent), with its
user `linearIndependent_algHom_toLinearMap`; both are reached only through
the association theorem, in its algebraic-group and Galois-descent inputs.

## Source

David Renard, *Représentations des groupes réductifs p-adiques*, French
edition dated 9 July 2026
(`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`),
Proposition VI.5.3 (i), printed p. 173 (PDF p. 179), and Proposition VI.7.3,
printed p. 185 (PDF p. 191). Aubert's "cuspidale" is Renard's
"supercuspidale", expressed by `IsLeviCuspidal`.

The Lean route differs from the source. Renard computes the Jacquet module
of an induction from supercuspidal data with the geometric lemma and then
passes to all of `Alg({I})` through the block decomposition. The proof here
instead extracts, from a nonzero Jacquet module of `E`, an irreducible common
subquotient of `E` and of an induction from `M_K`. It presents that
subquotient as a subquotient of an induction of cuspidal data from a standard
Levi inside `M_K`, and compares this with the cuspidal datum of `E` by the
association theorem. The resulting representative gives the standard `J ⊆ K`
with `rootAssociation i ν hN hZ I J n` and `levi i ν J = n (levi i ν I) n⁻¹`
in the orientation of the target. The block decomposition is not used.
