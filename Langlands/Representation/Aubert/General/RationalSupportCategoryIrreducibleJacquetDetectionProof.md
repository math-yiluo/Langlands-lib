# Irreducible Jacquet detection on the actual rational-point support categories

Module `Langlands.Representation.Aubert.General.RationalSupportCategoryIrreducibleJacquetDetectionProof`,
namespace `Langlands.Aubert.General.RationalPointFamily`.

The type of `rationalSupportCategoryIrreducibleJacquetDetection` is the whole,
unapplied proposition
`Langlands.Aubert.General.RationalPointFamily.RationalSupportCategoryIrreducibleJacquetDetectionStatement.{u, v}`
of the module `Langlands.Representation.Aubert.General.RationalSupportCategoryTargets`,
at independent universes `u` and `v`. The theorem has no parameters outside
that proposition. It depends on the axioms `propext`, `Classical.choice` and
`Quot.sound`.
[Statement](RationalSupportCategoryTargets.md)

## What is proved

The proposition quantifies over every field `k : Type u` with `ValuativeRel`,
`TopologicalSpace` and `IsNonarchimedeanLocalField`, which includes positive
characteristic, and every connected reductive group scheme `G` over `Spec k`,
which includes nonsplit and non-quasi-split groups. The group is literally
`RationalPoint k G.X` with the canonical evaluation topology `pointTopology`,
and the premises `LocallyCompactSpace`, `NonarchimedeanGroup` and `T2Space` for
that topology are kept. The data are an actual maximal split torus `i` and a
generic cocharacter `ν`, with the premises `hStandard` (standard cocharacters),
`hInter` (standard Levi intersections), `hRoots` (relative root system), `hN`
and `hZ` (point normalizer and centralizer comparisons), and `hU` and `hM`
(closedness of the standard unipotent radicals and Levis). The labels are the
actual `SimpleRoot i ν`, with the finite enumeration
`simpleRelativeRootFintype`. The families are `parabolic i ν`, `levi i ν` and
`unipotent i ν`. Empty simple-root sets and relative rank zero are included.
Complex representation carriers have universe `max (u + 1) v`.

Write `M_J` for `levi i ν J` and `r_J` for the actual normalized Jacquet
functor `jacquetFunctor (h J) (hU J)`, built from the semidirect decomposition
`h = isSemidirectDecomposition_of_standardCocharacterStatement i ν hStandard hG hi hν`.
Let `I` be a finite set of simple roots and `π` an irreducible smooth complex
representation in the support category `Alg({I})`
(`IsInSupportCategory` with the association `rootAssociation i ν hN hZ`).
Then there are a finite set `J` of simple roots and one rational point `n`
such that

- `rootAssociation i ν hN hZ I J n`,
- `∀ x, x ∈ M_J ↔ n⁻¹ * x * n ∈ M_I`, and
- `Nontrivial (r_J π)`.

The same `n` serves in the first two conclusions. Only the existence of some
associated `J` is asserted. No finite-length, admissibility,
finite-generation, exactness, compactness, endpoint, compact-limit or support
premise is added.

## Proof

The Lean term is one application.

```
rationalSupportCategoryIrreducibleJacquetDetection_of_cuspidalFactors
  rationalCuspidalJacquetFactorExtraction
```

- `rationalSupportCategoryIrreducibleJacquetDetection_of_cuspidalFactors`
  (module `RationalIrreducibleJacquetFactorDetection`) proves
  `RationalCuspidalJacquetFactorExtractionStatement.{u, v} →
  RationalSupportCategoryIrreducibleJacquetDetectionStatement.{u, v}`.
  [Conditional detection](RationalIrreducibleJacquetFactorDetection.md)
- `rationalCuspidalJacquetFactorExtraction` (module
  `RationalCuspidalJacquetFactorProof`) proves
  `RationalCuspidalJacquetFactorExtractionStatement.{u, v}` with no
  hypothesis. [Extraction](RationalCuspidalJacquetFactorProof.md)

Both are stated at the same independent universes `u` and `v`, so the
application has exactly the type of the target.

### The argument inside the conditional theorem

The conditional theorem introduces all data and premises of the target. It
installs the affine instance `hG.isAffineHom`, the monomorphism instance
`hi.isSplitSubtorus.mono`, the topology `pointTopology` and the enumeration
`simpleRelativeRootFintype`, all exactly as the target does. It then applies
`rationalAssociatedJacquetWitnessOfCuspidalFactors`, which applies the generic
`associatedJacquetWitnessOfCuspidalFactors`
([generic reduction](IrreducibleJacquetFactorDetectionReduction.md)) with
these inputs.

1. Factor existence. For irreducible `A`, simplicity of its monoid-algebra
   module gives `Nontrivial A`. Then `exists_irreducible_cuspidal_jacquet_subquotient`
   ([subquotient](RationalCuspidalJacquetSubquotient.md)) supplies a standard
   `J` with `Nontrivial (r_J A)` and an irreducible `IsLeviCuspidal`
   subquotient `τ` of `r_J A`. It combines `exists_nontrivial_isLeviCuspidal_jacquet`
   ([minimal Jacquet](RationalMinimalJacquet.md)), a minimal-cardinality
   choice of nonzero Jacquet module, with
   `SmoothRep.exists_isIrreducible_isSubquotient_of_nontrivial`
   ([irreducible subquotients](../../Category/IrreducibleSubquotientExistence.md)).
   Cuspidality passes to the subquotient by `IsLeviCuspidal.of_isSubquotient`,
   whose compact-limit inputs come from `hStandard` through
   `standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement`
   and `isLimitOfCompactSubgroups_subgroupOf`.
2. Factor extraction. This is `rationalCuspidalJacquetFactorExtraction`,
   specialized to the given data.
3. Transport of cuspidality. `isLeviCuspidal_conjugation`
   ([association invariance](RationalSupportAssociationInvariance.md))
   transports `IsLeviCuspidal` along an associating point and its Levi
   comparison.
4. Composition. `rootAssociation_mul`
   ([composition](RootAssociationComposition.md)) associates `I` to `J` at
   `m * n` when `n` associates `I` to `K` and `m` associates `K` to `J`.

The generic witness argument runs as follows. Since `π` is a subquotient of
itself, membership in `Alg({I})` gives a standard `K`, a point `n` with
`x ∈ M_K ↔ n⁻¹ * x * n ∈ M_I`, an association `I → K` at `n`, and an
irreducible cuspidal `σ` on `M_I` with `π` a subquotient of the normalized
induction from `M_K` of the conjugate `C_n σ`. Input 1 gives `J` with
`r_J π` nonzero and an irreducible cuspidal subquotient `τ` of `r_J π`.
`C_n σ` is irreducible by invariance of irreducibility under the continuous
equivalence `conjugationEquiv n hn`, and it is cuspidal by input 3. Input 2,
applied to `C_n σ`, `π` and `τ`, gives a point `m` with
`x ∈ M_J ↔ m⁻¹ * x * m ∈ M_K` and an association `K → J` at `m`. The returned
point is `p = m * n`. Input 4 gives the association `I → J` at `p`, and the
two Levi comparisons compose to `x ∈ M_J ↔ p⁻¹ * x * p ∈ M_I`. Nontriviality
of `r_J π` comes from input 1.

### The argument inside the extraction theorem

`rationalCuspidalJacquetFactorExtraction` applies
`rationalCuspidalJacquetFactorExtraction_of_jointBasis` to
`Langlands.BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence`
([joint basis](../../../BruhatTits/SpecialCompact/JointBasisProof.md)).
Exactness of the actual Jacquet functor
(`standardJacquetFunctor_map_isShortExact_of_standardCocharacterStatement`,
[unipotent regularity](RationalUnipotentRegularity.md)) makes `r_J π` a
subquotient of `r_J` of the induction. The geometric filtration of that
module has grades isomorphic to geometric terms of the cuspidal datum. Terms
with proper source vanish by cuspidality. Terms with full source and proper
target are inductions inside `M_J` from a proper standard Levi and have no
irreducible cuspidal subquotient. The remaining terms are conjugates of the
datum by a normalizer lift that satisfies the root association. The full
account is on the [extraction page](RationalCuspidalJacquetFactorProof.md).

## Transitive dependencies on classification, character independence, the geometric lemma and adjointness

The constants reachable from `rationalSupportCategoryIrreducibleJacquetDetection`
were enumerated by following every constant referenced in the type and the
value of each reachable declaration, opaque values included, over the
Library on which this module was compiled. The results are as follows.

### Geometric lemma (Renard VI.5.1)

The geometric lemma enters only through the extraction theorem.
`Langlands.Aubert.General.RationalPointFamily.exists_pointInducedJacquetGeometricFiltration`
supplies, at the displayed rational data, a finite filtration of `r_J (i_I σ)`
for every smooth `σ`, with grades isomorphic to the `geometricTermFunctor`
images of `σ` at the minimal double-coset representatives.
`pointGeometricObjectFiltrationOfEpsilonBalance` builds the support
filtration, and `pointCuspidalJacquetFactor_of_geometricFiltration` and
`pointProperTargetGeometricTermExclusion_of_standardInduction` carry out the
grade analysis. The reached constants of the module `GeometricK0Target` are
only the geometric-term definitions (`geometricTermFunctor`, the source and
target intersections and functors, the decomposition predicates), the
membership lemma `geometricIntersectionMembership` and two closedness lemmas
for the intersections, with `isClosed_map_conj`. No K0 expansion is used.
[Filtration](RationalInducedJacquetGeometricFiltration.md)

### Adjointness

Adjointness enters only through the extraction theorem, in the exclusion of
cuspidal subquotients of proper standard inductions inside `M_J`.
`Langlands.Aubert.General.FirstAdjointness.equiv` identifies intertwiners from
a smooth representation into a normalized induction with intertwiners from its
normalized Jacquet module. It is stated for a semidirect decomposition with
closed unimodular radical in a locally compact nonarchimedean group. The other
reached declarations of its module are `forward`, `backward`, `evaluation`,
`descendedEvaluation`, `orbitMap`, `evaluation_covariance`,
`evaluation_translate` and `quotient_covariance`.
[First adjointness](FirstAdjointness.md)
[Exclusion](RationalCuspidalExtractionFromSpecialVertex.md)

### Classification

No classification of representations is used: no Langlands classification
and no classification of irreducible representations by supports. From the
module `Langlands.Representation.Classification.SupercuspidalSupport` the
proof reaches only the subquotient lemmas `SmoothRep.isSubquotient_iff_exists`,
`SmoothRep.hom_hom_injective`, `SmoothRep.hom_hom_surjective` and
`SmoothRep.IsSubquotient.of_iso_right`.

The classification results reached concern algebraic groups, root data and
algebraic representations. They enter through the Bruhat–Tits construction
behind `jointSpecialCompactBasisExistence` and the structure theory of the
relative parabolics. They include:

- `Langlands.GroupScheme.localRankOneClassification`, the models of simply
  connected, absolutely almost-simple groups of split rank one over a
  nonarchimedean local field, with `Langlands.GroupScheme.localRankOneTitsIndex`
  for their Tits indices;
- `Langlands.GroupScheme.absolutelyAlmostSimpleCartanClassification` and
  `Langlands.LinearAlgebra.finiteCartanClassification`, the numbering of a
  Tits index by an irreducible finite Cartan matrix and the classification of
  finite Cartan matrices;
- `Langlands.GroupScheme.splitHighestWeightClassification`, irreducible
  algebraic representations of a split pinned group over a field by highest
  weight;
- `Langlands.GroupScheme.RelativeRoot.commutativeVectorClassification`, the
  vector group identifications over algebraically closed fields.

The scope of each, and the further structural theorems of the Bruhat–Tits
branch, are listed on the [extraction page](RationalCuspidalJacquetFactorProof.md).

### Character independence

No character-independence theorem for representations is used. The reached
constants of the module `Langlands.Representation.Smooth.FiniteLengthGrothendieck`
consist of the definition `SmoothRep.IsShortExact`. The reached
linear-independence lemmas concern characters and roots of algebraic tori and
root systems in the group-scheme and building theory, such as
`Langlands.GroupScheme.HasRelativeRootSystem.linearIndependent_simpleRelativeRoots`.

## Source

David Renard, *Représentations des groupes réductifs p-adiques*, French
edition dated 9 July 2026
(`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`).
The detection is the first paragraph of the proof of Théorème VI.5.4
(printed p. 174, PDF p. 180). For an irreducible subquotient `π₀` of an
induction of a supercuspidal `ρ`, Corollaire VI.2.1 gives a standard
parabolic `Q = LU` with `r_Q π₀` supercuspidal and nonzero. Proposition
VI.5.3(ii) (printed p. 173, PDF p. 179) then makes `L` conjugate to `M`.
An irreducible supercuspidal subrepresentation `ρ₀` of `r_Q π₀` is a
subquotient of `r_Q π` by exactness of `r_Q`, and Proposition VI.5.3(iii)
makes the cuspidal data `(L, ρ₀)` and `(M, ρ)` associated. In the Lean proof,
`exists_nontrivial_isLeviCuspidal_jacquet` plays the role of Corollaire
VI.2.1, and the extraction theorem that of exactness with Proposition
VI.5.3(ii),(iii). Renard's *supercuspidale* is the Library's `IsLeviCuspidal`,
the vanishing of every proper standard Jacquet restriction inside the Levi. The actual induction uses the positive half Haar modulus and
the actual Jacquet functor the inverse half, the reciprocal of Renard's
modular convention.
