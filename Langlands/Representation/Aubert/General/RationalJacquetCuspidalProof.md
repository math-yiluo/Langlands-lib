# Jacquet cuspidality of the actual support objects: proof

Module `Langlands.Representation.Aubert.General.RationalJacquetCuspidalProof`,
namespace `Langlands.Aubert.General.RationalPointFamily`.

The type of `rationalJacquetCuspidal` is the entire proposition
`Langlands.Aubert.General.RationalPointFamily.RationalJacquetCuspidalStatement.{u, v}`
of the module `Langlands.Representation.Aubert.General.RationalTerminalJacquet`,
at independent universes `u` and `v`. The theorem has no hypotheses of its own.
It depends on the axioms `propext`, `Classical.choice` and `Quot.sound`.
[Statement](RationalTerminalJacquet.md)
[Generic target](TerminalJacquet.md)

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
an arbitrary `LinearOrder` on the simple roots, and the standard families
`parabolic i ν`, `levi i ν` and `unipotent i ν`. The displayed premises are
kept unchanged:

* `hStandard` (`StandardCocharacterStatement`) and `hInter`
  (`StandardLeviIntersectionStatement`) for the standard families and their
  intersections with a Levi;
* `hRoots` for the relative root system;
* `hN` and `hZ` for the normalizer and centralizer comparisons;
* `hU` and `hM` for closedness of the standard unipotent radicals and Levis.

Empty subsets of simple roots and relative rank zero are included.

The conclusion is `TerminalJacquet.JacquetCuspidalStatement` on these data,
with complex carriers in universe `max (u + 1) v`. For every standard index
`I` and every smooth complex representation `E` of the group in the actual
support category `Alg({I})` (`TerminalJacquet.supportObjects`, that is
`IsInSupportCategory` with `rootAssociation i ν hN hZ`), the actual normalized
Jacquet module `r_I(E) = (jacquetFunctor (h I) (hU I)).obj E`, with
`h = isSemidirectDecomposition_of_standardCocharacterStatement i ν hStandard hG hi hν`,
satisfies `IsLeviCuspidal` in the closed Levi `levi i ν I`. That is, for
every proper `K' : Finset I`, the actual normalized Jacquet module of `r_I(E)`
along the inside-Levi decomposition
`isSemidirectDecomposition_in_levi i ν hInter hG hi hν I K'` (the standard
parabolic, Levi and radical of index `leviIndex I K'`, intersected with
`levi i ν I`) is a subsingleton. No finite-length, admissibility,
finite-generation, exactness, compactness, compact-limit, order, endpoint or
Coxeter premise is added, and `E` is not required to be irreducible or of
finite length.

## Proof

The Lean term applies a published conditional reduction to a published
unconditional theorem.

```
rationalJacquetCuspidal_of_jacquetVanishing
  rationalSupportCategoryJacquetVanishing
```

- `rationalJacquetCuspidal_of_jacquetVanishing` (module
  `RationalJacquetCuspidalReduction`) proves
  `RationalSupportCategoryJacquetVanishingStatement.{u, v} →
  RationalJacquetCuspidalStatement.{u, v}`, with the vanishing statement as
  its only hypothesis.
  [Reduction](RationalJacquetCuspidalReduction.md)
- `rationalSupportCategoryJacquetVanishing` (module
  `RationalSupportCategoryJacquetVanishingProof`) proves
  `RationalSupportCategoryJacquetVanishingStatement.{u, v}`, Renard,
  Propositions VI.5.3 (i) and VI.7.3, on the actual families: if no standard
  `J ⊆ K` has a rational point `n` with `rootAssociation i ν hN hZ I J n` and
  `∀ x, x ∈ levi i ν J ↔ n⁻¹ * x * n ∈ levi i ν I`, then the actual
  normalized Jacquet module along `K` of every smooth member of `Alg({I})`
  is a subsingleton. It has no hypotheses.
  [Vanishing](RationalSupportCategoryJacquetVanishingProof.md)

The two propositions are instantiated at the same universes `u` and `v`, so
the vanishing statement is used at exactly the field, group, torus,
cocharacter, premises and carriers quantified by the target.

The reduction argues as follows, for given data, `I`, `E ∈ Alg({I})` and
proper `K' : Finset I`, with `K = leviIndex I K'`.

1. **Root count.** `not_rootAssociation_of_subset_leviIndex` shows that no
   `J ⊆ K` is associated to `I` by any point. `rootAssociation_card_eq`
   (module `RootAssociationLaws`) gives `I.card = J.card` for an associated
   `J`, while `J.card ≤ K.card = K'.card < I.card` by `card_leviIndex` and
   `Finset.card_lt_iff_ne_univ`. So the premise of the vanishing statement
   at the pair `(I, K)` holds: the association conjunct is refuted, and the
   Levi-conjugation equivalence is kept with its exact orientation.
2. **Support vanishing.** The vanishing statement, at the same data and the
   pair `(I, K)`, makes the carrier of the ambient normalized Jacquet module
   `(jacquetFunctor (h K) (hU K)).obj E` a subsingleton.
3. **Transitivity.** `standardJacquetStagesIso_of_standardCocharacterStatement`
   at `I`, `K'` and `hM I` is a natural isomorphism
   `jacquetFunctor (h I) (hU I) ⋙ leviNormalizedJacquetFunctor … (hU K) ≅
   jacquetFunctor (h K) (hU K)`, whose inside-Levi decomposition is the one
   of the target. It applies `standardJacquetStagesIso_of_standardProjection`
   (module `RationalJacquetTransitivity`), built on `standardJacquetStagesIso`
   (module `RationalJacquetStages`), the generic normalized Jacquet functor in
   stages `normalizedJacquetStagesIso` (module `JacquetStages`, through the
   localization tower of `Langlands.Representation.Jacquet.LocalizationTower`)
   and the Haar-character identity `standardJacquetModulus_stages`. Its two
   further inputs are derived from the displayed data: continuity of the
   standard projections by `continuous_standard_projection`, and the
   compact-limit property of the restricted radical by
   `standardLeviUnipotent_isLimitOfCompactSubgroups` (module
   `RestrictedLeviTopology`) from
   `standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement`.
4. **Transport.** `subsingleton_of_smoothRepIso` carries subsingletonness
   back along the component of this isomorphism at `E`. The inside-Levi
   Jacquet functor followed by the pullback along the subgroup equivalence
   has the same carrier as the inside-Levi Jacquet module that
   `IsLeviCuspidal` requires, so the goal closes.

When `I = ∅` there is no proper `K' ⊂ I`, and the conclusion holds without
the vanishing statement.

The vanishing theorem itself applies
`rationalSupportCategoryJacquetVanishing_of_dynamicCompact_and_association`
(module `RationalJacquetVanishingFromDynamicCompactness`) to
`Langlands.BruhatTits.dynamicParabolicQuotientCompact` (compactness of the
dynamic parabolic quotients) and `rationalCuspidalSupportAssociation` (Renard,
Théorème VI.5.4, (iv) ⇒ (i), on the actual families). From a nonzero Jacquet
module of `E` along `K` it extracts an irreducible common subquotient of `E`
and of a normalized induction from `M_K`, presents it in an induction of
cuspidal data from a standard Levi `M_J` with `J ⊆ K`, and compares that
datum with the cuspidal datum of `E` by the association theorem. The product
of the two representatives associates `I` to `J`. The argument works with
actual smooth modules and subquotients, with no Grothendieck group and no
finite length of `E`.
[Association](RationalCuspidalSupportAssociationProof.md)
[Assembly](RationalJacquetVanishingFromDynamicCompactness.md)

## Transitive dependencies

The account below concerns the set of constants reachable from
`rationalJacquetCuspidal` by repeatedly following the constants that occur in
types and values, including proofs of theorems, constructors of inductive
types and recursor rules. It was computed in the Lean environment of the
Library with the module above. Three facts organize it.

* Apart from `rationalJacquetCuspidal` itself, every reachable constant is
  reachable from `rationalSupportCategoryJacquetVanishing` or from
  `rationalJacquetCuspidal_of_jacquetVanishing`.
* The constants reachable from the reduction but not from the vanishing
  theorem lie in the modules `RationalJacquetCuspidalReduction`,
  `RationalTerminalJacquet` (the target statement), `TerminalJacquet`
  (`supportObjects` and `JacquetCuspidalStatement`), `RationalJacquetTransitivity`,
  `RationalJacquetStages`, `JacquetStages`, `RestrictedLeviTopology`,
  `RootAssociationLaws` (`rootAssociation_card_eq`) and `Parabolic` of
  `Langlands.Representation.Aubert.General`, in
  `Langlands.Representation.Jacquet.LocalizationTower` (the tower data
  `Langlands.Jacquet.Localization.TowerDatum` and its iterated
  coinvariants), and in two Mathlib modules, through
  `Finset.card_lt_iff_ne_univ`, `Finset.card_eq_iff_eq_univ` and
  `Subgroup.inf_normalizer_le_normalizer_sup`.
* None of these reduction-only constants has a name containing, in any
  letter case, `adjoint`, `adjunction`, `frobenius`, `geometric`, `mackey`,
  `classif`, `independen`, `langlandsquotient`, `tempered` or `zelevinsky`.

So the representation-theoretic dependencies of this theorem are those of
`rationalSupportCategoryJacquetVanishing`, recorded in its Markdown and,
through it, in the ledgers of the association theorem and of
`rationalCuspidalJacquetFactorExtraction`, together with the reduction route
above (Jacquet transitivity, root counting and topology adapters).
[Vanishing ledger](RationalSupportCategoryJacquetVanishingProof.md)
[Association ledger](RationalCuspidalSupportAssociationProof.md)
[Extraction ledger](RationalCuspidalJacquetFactorProof.md)

### Geometric lemma (Renard VI.5.1)

The geometric lemma enters only through the vanishing theorem: every
reachable constant of the namespace `Langlands` whose name contains
`geometric` or `mackey` (in any letter case) is reachable from
`rationalSupportCategoryJacquetVanishing`. The names containing `Mackey` are
exactly `Langlands.Geometric.closedSubgroupMackeyFiltration`,
`Langlands.Geometric.ClosedSubgroupMackeyFiltration` and its auxiliary
proof. As recorded in the vanishing ledger, it is reached by the extraction
step of the association theorem, through
`exists_pointInducedJacquetGeometricFiltration` and the natural Mackey
support filtration of Bernstein–Zelevinsky 1977, 5.2, whose scope is two
closed subgroups `P`, `Q` of a nonarchimedean locally compact Hausdorff
sigma-compact group with a supplied finite ordering of the `(P, Q)`-double
cosets whose initial unions are open, for all smooth complex
representations of `P`, with no admissibility or length condition.
[Mackey filtration](../../Geometric/ClosedSubgroupMackeyProof.md)

### Adjointness

Every reachable constant of the namespace `Langlands` whose name contains
`adjoint`, `adjunction` or `frobenius` (in any letter case) is reachable from
the vanishing theorem; the reduction route adds none. The representation
adjointness used is first adjointness only,
`Langlands.Aubert.General.FirstAdjointness.equiv`: intertwiners from a smooth
representation of the ambient group into a normalized induction correspond
to intertwiners from the normalized Jacquet module. Its scope is a
semidirect decomposition with closed radical satisfying `IsUnimodularModulus`
in a locally compact nonarchimedean group, with independent group and
carrier universes, and with neither finite length nor quotient compactness.
It is used through `CuspidalEmbedding.adjointOfJacquetMap` and
`JacquetCommonConstituent.of_nontrivial_jacquet`, as the vanishing ledger
records. No reachable constant has a name containing `secondadjoint` in any
letter case. The other reachable names of the namespace `Langlands`
containing `adjoint` concern adjoint group schemes and adjoint quotients,
the adjoint representation of a group scheme on its Lie algebra, adjoint
(conjugate-transpose) matrices in the Hermitian, quaternionic, symplectic
and special-linear constructions, and adjoint translations of buildings.
Those containing `adjunction` are the coinvariant adjunction of faithfully
flat coalgebra descent and Hom-equivalences of corepresented functors.
Those containing `frobenius` concern Frobenius endomorphisms and Frobenius
elements in Galois descent, finite fields and local class field theory;
none of them is a Frobenius reciprocity for representations.
[First adjointness](FirstAdjointness.md)

### Classification

No classification of smooth representations of the reductive group is used.
No reachable constant has a name containing `LanglandsClassification`,
`LanglandsQuotient`, `Tempered` or `Zelevinsky` in any letter case. Every
reachable constant of the namespace `Langlands` whose name contains
`classif` (in any letter case) is reachable from the vanishing theorem. As
recorded in its ledger, these are statements, auxiliary lemmas and the
structural classifications behind the extraction step of the association
theorem (local rank one, absolutely almost simple Cartan, finite Cartan,
split highest weight and commutative vector classifications, and two
propositions on Cartan double cosets), none of which concerns
representations of the reductive group.

### Character independence

No theorem on linear independence of characters of smooth representations
is used. The character-independence results reached are Mathlib's
`linearIndependent_monoidHom` (Dedekind: monoid homomorphisms from a
`MulOneClass` into a commutative domain are linearly independent) and
`linearIndependent_algHom_toLinearMap`; both are reachable from the vanishing
theorem, and as recorded in its ledger they enter through the
algebraic-group and Galois-descent inputs of the association theorem. The
Library's own applications of this kind that are reached are
`Langlands.LinearAlgebra.GaloisFixedBasis.linearIndependent_automorphisms`
and `Langlands.GroupScheme.Descent.galoisFunctions_linearIndependent`
(linear independence of the automorphisms of a field extension, from
`linearIndependent_monoidHom`) and
`Langlands.GroupScheme.CharacterUnits.linearIndependent_unit` (the rational
characters of a group scheme are linearly independent in its coordinate
ring). The other reachable names of the namespace `Langlands` containing
`independen` concern linear and algebraic independence of roots, coroots,
vectors and polynomials, and independence statements in Galois descent,
Tits indices and buildings. All of these are reachable from the vanishing
theorem.

## Source

Anne-Marie Aubert, erratum to "Dualité dans le groupe de Grothendieck de la
catégorie des représentations lisses de longueur finie d'un groupe réductif
p-adique" (`aubert-1996-duality-erratum`, SHA256
`d76b3ef9ea2310d1a3129da990c1abd6c304027e3e939a5a1f06c666978c145f`),
Remark (1), printed p. 4690, with `Alg({I})` defined on printed p. 4687.
The remark states `D̃_{L_I}(r_{L_I}(E)) = r_{L_I}(E)` for every
`E ∈ Alg({I})` without proof; that equality rests on the cuspidality of
`r_{L_I}(E)` in `L_I`, which is the assertion proved here. Aubert's
"cuspidale" is Renard's "supercuspidale", expressed by `IsLeviCuspidal`.
The vanishing input is David Renard, *Représentations des groupes réductifs
p-adiques*, French edition dated 9 July 2026
(`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`),
Propositions VI.5.3 (i) and VI.7.3.

The Lean route is the standard argument: the Jacquet module along a proper
standard Levi inside `M(I)` is identified by actual normalized transitivity
with an ambient `r_K`, `K ⊊ I`; no standard Levi inside `M(K)` is associated
to `M(I)`, by root counting; and support vanishing applies. The vanishing
step does not follow Renard's block-decomposition route, as its Markdown
explains. Aubert's Proposition 3.2 and its original application are not
used.
