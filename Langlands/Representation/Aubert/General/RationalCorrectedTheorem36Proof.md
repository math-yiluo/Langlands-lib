# Corrected Theorem 3.6 on the actual rational-point smooth category: proof

Module `Langlands.Representation.Aubert.General.RationalCorrectedTheorem36Proof`,
namespace `Langlands.Aubert.General.RationalPointFamily`.

The theorem `rationalCorrectedTheorem36` proves exactly the published
proposition `RationalCorrectedTheorem36Statement.{u, v}`
(module `RationalCorrectedTheorem36`, [statement](RationalCorrectedTheorem36.md)).
It has no hypotheses.

```
theorem rationalCorrectedTheorem36 : RationalCorrectedTheorem36Statement.{u, v}
```

The field universe `u` and the carrier parameter `v` are independent universe
parameters of the theorem. The proof uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

## What is proved

Let `k : Type u` be any nonarchimedean local field, of characteristic zero or
positive characteristic. Let `G` be a connected reductive group scheme over
`Spec k` (`hG`), `i : T → G` a maximal split torus (`hi`) and `ν` a generic
cocharacter (`hν`). The group is `G(k) = RationalPoint k G.X` with the
evaluation topology `pointTopology`; local compactness, the nonarchimedean
group property and Hausdorffness of `G(k)` are instance premises of the
proposition. The proposition further quantifies over the structural premises
it displays, and the theorem keeps all of them:

- `hStandard : StandardCocharacterStatement`,
  `hOrder : StandardParabolicOrderStatement`,
  `hEndpoints : StandardParabolicEndpointsStatement` and
  `hInter : StandardLeviIntersectionStatement`;
- a relative root system `hRoots : HasRelativeRootSystem i`;
- the point normalizer and centralizer comparisons
  `hN : HasPointNormalizerComparison i` and
  `hZ : HasPointCentralizerComparison i`;
- closedness `hU` of every standard unipotent point subgroup
  `unipotent i ν I`, closedness `hM` of every standard Levi point subgroup
  `levi i ν I`, and the compact-limit property `hUc` of every
  `unipotent i ν I`;
- a linear order on the simple relative roots `SimpleRoot i ν`, whose finite
  enumeration is `simpleRelativeRootFintype` built from `hRoots`, and a
  standard subset `I`.

At these data the theorem gives the generic statement
`CorrectedTheorem36Statement.{u, u, max (u + 1) v}`
([generic target](CorrectedTheorem36.md)) for the literal families
`parabolic i ν`, `levi i ν` and `unipotent i ν`, with the semidirect
decompositions, unimodularity, monotonicity, root association, endpoints and
inside-Levi decompositions that the statement builds from the premises above.
That is: every smooth complex representation `E` of `G(k)` with carrier in
`Type (max (u + 1) v)` that lies in the actual support category `Alg({I})`
(`IsInSupportCategory … I … E`, with association `rootAssociation i ν hN hZ`)
satisfies `StandardComplex.IsExactBeforeTerminal … E I`. So for every
removed-root degree `k < |S| - |I|`, the kernel of the actual differential of
the actual normalized complex in degree `k` equals its incoming image
`boundary … k`: the range of the differential in degree `k - 1` when `k > 0`,
and zero when `k = 0`.

**The initial term and `E`.** Published lemmas identify the initial term of
the complex with `E`; this module does not restate them. The endpoint premise
`hEndpoints` gives `parabolic i ν univ = ⊤` (`standardParabolic_univ`) and
`unipotent i ν univ = ⊥` (`standardUnipotent_univ`, both in module
`RationalStandardComplex`), and the statement passes exactly these identities
to `CorrectedTheorem36Statement`. From them,
`rationalInitialEquiv hEndpoints E` (module `RationalStandardComplex`,
specializing `StandardComplex.initialEquiv`) is an equivariant linear
equivalence from `E` onto the actual degree-zero term
`rationalDegreeObject … E 0`, the removed-root degree in which no simple root
is removed. Its underlying map is the actual initial map `rationalInitialMap`,
and the first arrow from `E` is `rationalInitialDifferential`, the degree-zero
differential composed with this map. The two endpoint cases are:

- If `I` is not the whole set of simple roots, the terminal degree
  `|S| - |I|` is positive and the conclusion at `k = 0` says that the
  degree-zero differential has zero kernel. Then
  `StandardComplex.initialDifferential_injective_of_exact` (module
  `StandardExactness`), applied with the two endpoint identities, gives
  injectivity of the first arrow from `E`.
- If `I` is the whole set of simple roots, the terminal degree is `0`. This
  includes every group of relative rank zero, where `SimpleRoot i ν` is empty
  and `I = ∅` is the whole set. The conclusion is then vacuous
  (`StandardComplex.isExactBeforeTerminal_univ`, module `StandardExactness`).
  The retained quotient `rationalSharpObject … E I` is the degree-zero term
  modulo its incoming boundary,
  which is `⊥` in degree zero by definition (`Complex.boundary`, module
  `Terminal`). So the projection `rationalTerminalProjection … E 0` onto the
  retained quotient is surjective (`rationalTerminalProjection_surjective`)
  with kernel `⊥` (`rationalTerminalProjection_ker`, both in the statement's
  module `RationalCorrectedTheorem36`), and composed with
  `rationalInitialEquiv hEndpoints E` it identifies `E` with the retained
  quotient.

No hypothesis restricts this scope. The group may be nonsplit or
non-quasi-split, and groups of relative rank zero are included. The subset `I`
may be empty, and the type `SimpleRoot i ν` may itself be empty. The
representation `E` needs no finite-length, irreducibility, admissibility or
finite-generation assumption. The terminal cokernel in degree `|S| - |I|` is
retained; the theorem does not assert that it vanishes. No finite Weyl group,
Coxeter system, root-sign or Levi Weyl comparison is a premise: the proof
derives them, as described below.

## The Lean proof

The proof is the term

```
rationalCorrectedTheorem36_of_inputs.{u, v}
  { bruhat := Langlands.GroupScheme.rationalBruhat.{u}
    gradedVanishing := rationalCorrectedGradedVanishing.{u, v}
    gradedTransition := rationalCorrectedGradedTransitionStatement.{u, v}
    inductionJacquet := rationalSupportCategoryInductionJacquet.{u, v}
    exactnessDetection := rationalSupportCategoryExactnessDetection.{u, v} }
```

The reduction `rationalCorrectedTheorem36_of_inputs` (module
`RationalCorrectedExactnessReduction`,
[page](RationalCorrectedExactnessReduction.md)) concludes
`RationalCorrectedTheorem36Statement.{u, v}` from a value of the structure
`RationalCorrectedExactnessInputs.{u, v}`. Its five fields are propositions,
and each is filled by a theorem of the Library with no hypotheses of its own;
each proposition quantifies over its own premises, which the reduction
instantiates.

1. **Rational Bruhat decomposition.** `Langlands.GroupScheme.rationalBruhat`
   (module `Langlands.GroupScheme.Rational.RationalBruhatProof`) proves
   `RationalBruhatStatement.{u}`: for a maximal split torus `i` of a connected
   reductive `G` over any field and a generic cocharacter `ν`, `G(k)` is the
   union of the double cosets `P(k) n P(k)` of the rational parabolic
   `Dynamic.parabolic (ν ≫ i)` over the normalizing points `n` (Borel–Tits
   5.15, Milne 25.27).
   [Statement](../../../GroupScheme/Rational/Statement.md)
   [Proof](../../../GroupScheme/Rational/RationalBruhatProof.md)
2. **Corrected graded vanishing.** `rationalCorrectedGradedVanishing`
   (module `RationalCorrectedGradedVanishingProof`) proves
   `RationalCorrectedGradedVanishingStatement.{u, v}`: for `E` in `Alg({I})`,
   a nonzero change of the corrected support filtration of `r_I(E_J)` at the
   length-ordered Weyl element `w` forces, for every normalizer lift `m` of
   `w⁻¹`, a standard `K ⊆ J` with `M(K) = m⁻¹ M(I) m` (Aubert erratum,
   pp. 4688–4689, with the double-coset correction of Ban–Jantzen).
   [Statement](RationalCorrectedFiltrationTargets.md)
   [Proof](RationalCorrectedGradedVanishingProof.md)
3. **Corrected graded transitions.** `rationalCorrectedGradedTransitionStatement`
   (module `RationalCorrectedGradedTransitionProof`) proves
   `RationalCorrectedGradedTransitionStatement.{u, v}`: on every surviving
   grade the graded piece of that filtration is identified with
   `Ad(w⁻¹)(r_{L_K}(E))` by surjections with kernel the previous step, under
   which the actual Jacquet transitions of the normalized complex become
   identity maps (Aubert erratum, pp. 4688–4690, with the same correction).
   [Statement](RationalCorrectedFiltrationTargets.md)
   [Proof](RationalCorrectedGradedTransitionProof.md)
4. **Induction–Jacquet stability.** `rationalSupportCategoryInductionJacquet`
   (module `RationalSupportCategoryInductionJacquetProof`) proves
   `RationalSupportCategoryInductionJacquetStatement.{u, v}`: `Alg({I})` is
   stable under `i_{L_K} ∘ r_{L_K}` for every standard Levi `L_K` (Renard,
   Théorème VI.7.2 and Proposition VI.7.3).
   [Statement](RationalSupportCategoryTargets.md)
   [Proof](RationalSupportCategoryInductionJacquetProof.md)
5. **Exactness detection.** `rationalSupportCategoryExactnessDetection`
   (module `RationalSupportCategoryExactnessDetection`) proves
   `RationalSupportCategoryExactnessDetectionStatement.{u, v}`: for smooth
   `A → B → C` with `B` in `Alg({I})`, exactness at `B` is equivalent to
   exactness of the normalized Jacquet sequences along every standard Levi
   `L_J` associated to `L_I` (Aubert erratum, p. 4687).
   [Statement](RationalSupportCategoryTargets.md)
   [Proof](RationalSupportCategoryExactnessDetection.md)

The universe arguments are written explicitly. The structure
`RationalCorrectedExactnessInputs.{u, v}` requires the Bruhat statement at
field universe `u` and the other four at `.{u, v}`; the five theorems hold at
every universe, so the term has type `RationalCorrectedTheorem36Statement.{u, v}`
with no further argument.

The proof of `canonicalRationalCorrectedTheorem36Reduction` (module
`CanonicalRationalCorrectedTheorem36ReductionProof`) also obtains this
proposition by `rationalCorrectedTheorem36_of_inputs`, as an intermediate
step under the hypotheses of that reduction. The present theorem has no
hypotheses.

## Inside the reduction

The argument below is the one implemented by the reduction and the modules it
uses; the pages of those modules describe each step. Each declaration named
here was checked to be reachable from `rationalCorrectedTheorem36`.

**Premises of the target.** `rationalCorrectedTheorem36_of_inputs`
introduces all premises of the target, including the endpoint premise
`hEndpoints`, which it does not use, and applies
`rationalIsExactBeforeTerminal_of_inputs` (same module). The endpoint identities
enter only the statement of `CorrectedTheorem36Statement`, whose conclusion
does not depend on them; they serve the identification of the initial term
with `E` described above.

**Derived Coxeter and Weyl data.** `rationalIsExactBeforeTerminal_of_inputs`
builds `D := rootSpanPointCoxeterData i ν hN hZ hG hi hRoots hν` (module
`RationalRootSpanCoxeterComparisons`). From the target's relative root system
and point comparisons it gives finiteness of the relative Weyl group
`Weyl i` (normalizer modulo the full centralizer), a Coxeter matrix
`D.matrix`, an actual Coxeter system `D.system` on `torusPoints i`, the
root-length comparison `D.rootLength` and the Levi Weyl identification
`D.leviWeyl`. The positive-simple-reflection comparison is
`positiveSimpleReflectionComparison_of_rootLength` (module
`RationalSuppliedCoxeterComparisons`) applied to `D.rootLength`. The graded
vanishing and graded transition theorems are applied to this system.

**Bruhat cover, association and support.** `standardBruhatCover_of_rationalBruhat`
(module `RationalCorrectedExactnessReduction`) turns the rational Bruhat
decomposition into the cover `IsBruhatCover (torusPoints i) (P ∅) (P J)` for
every standard `J`, using `hStandard`, `hOrder` and `hN`. Association
preserves the cardinality of root subsets by `rootAssociation_card_eq`
(module `RootAssociationLaws`), and membership in the support category passes
to associated subsets by `rationalSupportCategoryAssociationInvariance`
(module `RationalSupportAssociationInvariance`). With the remaining fields
these give a value of `JacquetComplex.CorrectedExactnessInputs`, and
`JacquetComplex.isExactBeforeTerminal_of_inputs` (module
`CorrectedExactnessReduction`, [page](CorrectedExactnessReduction.md))
concludes, through `isExactBeforeTerminal_of_correctedTargets`.

**Support membership of the degree objects.** `degreeObject_isInSupportCategory`
(module `CorrectedExactnessReduction`) proves that every homogeneous degree
object of the actual complex of `E` lies in `Alg({I})`: each coordinate has
the form `i_{S∖s} r_{S∖s}(E)` and lies there by induction–Jacquet stability,
and the finite family of coordinate projections is jointly injective, so
`IsInSupportCategory.of_jointlyInjective` (module
`SharpSupportRetentionReduction`) applies.

**Reflection to Jacquet modules.** `isExactBeforeTerminal_of_jacquet`
(module `JacquetExactness`, [page](JacquetExactness.md)) uses exactness
detection at each degree object to reduce the required exactness to range–kernel
equality, and degree-zero injectivity, of the differentials of the actual
normalized Jacquet diagram along every standard `L_J` associated to `L_I`.

**Finite filtration and graded pieces.** For each such `J`,
`associated_degreeDifferential_exact_of_targets` and
`associated_degreeDifferential_injective_zero_of_targets` (module
`CorrectedGradedExactness`, [page](CorrectedGradedExactness.md)) supply these
Jacquet conclusions, below the threshold `|S| - |I| = |S| - |J|`. They filter
the Jacquet diagram by the corrected support filtration, indexed by the
length-ordered elements of the finite relative Weyl group (module
`CorrectedDegreeFiltration`, [page](CorrectedDegreeFiltration.md)). The
filtration starts at zero (`degreeFiltration_zero`), reaches the whole degree
object at the length of the Weyl list by the Bruhat cover
(`degreeFiltration_length`), and is preserved by the actual signed
differentials (`degreeDifferential_preserves_degreeFiltration`). On each
graded piece, `graded_cases` uses graded vanishing, the Levi Weyl
identification and double-coset minimality: either consecutive steps agree,
or the piece is a Boolean contraction built from the graded transitions, whose
exactness strictly before `|S| - |I|` and degree-zero injectivity are
`CutComplex.Diagram.Subdiagram.range_eq_ker_of_survives` and
`injective_zero_of_survives` (module `CorrectedGradedContraction`), the
signed Boolean (Koszul) contraction. Finally
`degreeDifferential_exact_of_graded` and
`degreeDifferential_injective_of_graded` lift graded exactness through this
finite filtration by `Langlands.FiniteFiltered.range_eq_ker_of_graded_exact`
and `Langlands.FiniteFiltered.injective_of_graded_injective` (module
`Langlands.Representation.Filtration.FiniteFilteredExactness`,
[page](../../Filtration/FiniteFilteredExactness.md)). The filtration is finite
in the Weyl index, not in the length of `E`.

## Dependencies

Declarations used by name in this module:
`RationalCorrectedTheorem36Statement` (`RationalCorrectedTheorem36`),
`rationalCorrectedTheorem36_of_inputs` and the structure
`RationalCorrectedExactnessInputs` (`RationalCorrectedExactnessReduction`),
`Langlands.GroupScheme.rationalBruhat`
(`Langlands.GroupScheme.Rational.RationalBruhatProof`),
`rationalCorrectedGradedVanishing` (`RationalCorrectedGradedVanishingProof`),
`rationalCorrectedGradedTransitionStatement`
(`RationalCorrectedGradedTransitionProof`),
`rationalSupportCategoryInductionJacquet`
(`RationalSupportCategoryInductionJacquetProof`) and
`rationalSupportCategoryExactnessDetection`
(`RationalSupportCategoryExactnessDetection`). The module imports exactly
these six modules other than the statement module, which is imported through
the reduction. Module names without a prefix are in
`Langlands.Representation.Aubert.General`.

### Transitive dependencies

The account below concerns the set of constants reachable from
`rationalCorrectedTheorem36` by repeatedly following the constants that occur
in types and values (including proofs of theorems, constructors of inductive
types and recursor rules). This set was computed in the Lean environment of
the Library with this module, together with the same sets for the reduction
`rationalCorrectedTheorem36_of_inputs` and the five theorems of the proof
term. Apart from `rationalCorrectedTheorem36` itself, every reachable constant
is reachable from one of these six. So the dependency accounts recorded on
the pages of the five theorems, and on the pages they cite, together with the
reduction route described above, cover this theorem.

- **Langlands classification.** No reachable constant has a name containing
  `LanglandsClassification`, `LanglandsQuotient`, `Tempered`, `Zelevinsky` or
  `Multisegment`. The only reachable constants of modules under
  `Langlands.Representation.Classification` are seven general lemmas on
  subquotients and morphisms of smooth representations in
  `Langlands.Representation.Classification.SupercuspidalSupport`, in the
  namespace `Langlands.SmoothRep` (`isSubquotient_iff_exists`,
  `IsSubrepresentation.isSubquotient`, `IsSubquotient.of_iso_right`,
  `IsQuotient.isSubquotient`, `hom_hom_injective`, `hom_hom_surjective` and
  an auxiliary matcher of the first); none of them is a classification. No reachable constant of a module under
  `Langlands.Representation.Aubert` has a name containing `Duality`,
  `duality`, `Involution` or `involution`.
- **Other classifications.** The reachable constants of the namespace
  `Langlands` whose names contain `Classification` or `classification` are,
  apart from statements and auxiliary lemmas, the structural classifications
  `Langlands.GroupScheme.localRankOneClassification`,
  `Langlands.GroupScheme.absolutelyAlmostSimpleCartanClassification`,
  `Langlands.LinearAlgebra.finiteCartanClassification` and
  `Langlands.GroupScheme.RelativeRoot.commutativeVectorClassification`; the
  two Cartan double-coset propositions
  `Langlands.Plancherel.RenardCartan.HasSameCompactLeviClassification` and
  `Langlands.Plancherel.RenardCartan.HasSpecialCompactValuationClassification`;
  and `Langlands.GroupScheme.splitHighestWeightClassification`, the
  classification of irreducible finite-dimensional algebraic representations
  of a group scheme with a supplied split pinning, over an arbitrary field, by
  their dominant highest weight. All of them are reachable from graded
  vanishing, from induction–Jacquet stability and from exactness detection;
  `commutativeVectorClassification` is also reachable from the graded
  transitions. None is reachable from the reduction or from the Bruhat
  decomposition, and none classifies smooth complex representations of the
  rational-point group. Their scopes are recorded on the
  [graded vanishing page](RationalCorrectedGradedVanishingProof.md).
- **Adjointness.** First adjointness,
  `Langlands.Aubert.General.FirstAdjointness.equiv`
  ([page](FirstAdjointness.md)), is reachable from graded vanishing, from
  induction–Jacquet stability and from exactness detection, and not from the
  reduction, the Bruhat decomposition or the graded transitions; so are the
  components of its construction in the same module (`evaluation`,
  `evaluation_translate`, `evaluation_covariance`, `descendedEvaluation`,
  `forward`, `orbitMap`, `quotient_covariance` and `backward`). Its scope is
  a semidirect decomposition with closed radical satisfying
  `IsUnimodularModulus` in a locally compact nonarchimedean group, with no
  finite-length or quotient-compactness requirement. The morphism
  `Langlands.Aubert.General.CuspidalEmbedding.adjointOfJacquetMap` (module
  `CuspidalQuotientEmbedding`), defined as the inverse of
  `FirstAdjointness.equiv` applied to a morphism out of a Jacquet module, and
  its injectivity lemma `adjointOfJacquetMap_injective` are reachable from
  graded vanishing and from induction–Jacquet stability. The adjoint is
  defined for every morphism `q` from the normalized Jacquet module of a
  smooth representation `A` of the locally compact nonarchimedean group to a
  smooth representation `B` of the Levi subgroup, under the same semidirect,
  closed-radical and `IsUnimodularModulus` data. The injectivity lemma has
  narrower scope: when `A` is irreducible, `B` is nonzero and `q` is
  surjective, the adjoint of `q` from `A` into the normalized induction of
  `B` is injective. Six reachable constants have `Reciprocity` or
  `reciprocity` in their names, all from the character-twisted reciprocity
  module `Langlands.Representation.Jacquet.ReciprocityProof`
  ([page](../../Jacquet/ReciprocityProof.md)), and all are reachable from
  graded vanishing, from induction–Jacquet stability and from exactness
  detection. Three of them are named public declarations: the evaluation at
  the identity `Langlands.Jacquet.CharacterReciprocity.evaluation` and its
  two lemmas `evaluation_translate` and `evaluation_covariance`. The other
  three, `evaluation._proof_1`, `evaluation._proof_2` and
  `evaluation._proof_3`, are proof lemmas that the elaborator generates for
  `evaluation`. Every declaration of that module lies in the namespace
  `Langlands.Jacquet.CharacterReciprocity` or is
  `Langlands.Jacquet.characterReciprocity`, so no further declaration of it
  is reachable. The three named declarations are stated over a topological
  group `G` and a single subgroup `P`, with a
  complex representation `ρ` of `G`, a complex representation `σ` of `P` and
  a smooth character `χ` of `P`. For an intertwiner `F` from `ρ` into the
  normalized smooth induction of `σ` twisted by `χ`, `evaluation` is the
  linear map `v ↦ F(v)(1)`; `evaluation_translate` states that its value at
  `ρ(g)v` is `F(v)(g)`; and `evaluation_covariance` states that its value at
  `ρ(p)v`, for `p ∈ P`, is `χ(p)` times `σ(p)` applied to `F(v)(1)`. The
  subgroup `N ≤ P` normalized by `P`, and the invariance hypotheses on `σ` and
  `χ` along `N`, enter only the descent to `N`-coinvariants and the quotient
  action used by the reciprocity equivalence, which is not reached: the
  reciprocity theorem `Langlands.Jacquet.characterReciprocity` and its
  equivalence `CharacterReciprocity.equivalence` are not reachable. No
  reachable constant has a name containing `SecondAdjoint` or
  `secondAdjoint`.
- **Geometric lemma (Renard VI.5.1).** The rational filtration
  `exists_pointInducedJacquetGeometricFiltration` (module
  `RationalInducedJacquetGeometricFiltration`) and the closed-subgroup
  filtration `Langlands.Geometric.closedSubgroupMackeyFiltration`
  (Bernstein–Zelevinsky 1977, 5.2) are reachable from graded vanishing, from
  induction–Jacquet stability and from exactness detection, and not from the
  reduction, the Bruhat decomposition or the graded transitions. Their scopes
  are recorded on the
  [graded vanishing page](RationalCorrectedGradedVanishingProof.md); neither
  has an admissibility or length condition.
- **Single-orbit extension.** The theorem
  `Langlands.Geometric.closedOrbitSectionExtension` (module
  `Langlands.Representation.Geometric.OrbitSectionExtensionProof`,
  [page](../../Geometric/OrbitSectionExtensionProof.md)) proves the
  proposition `Langlands.Geometric.ClosedOrbitSectionExtension`
  ([statement](../../Geometric/OrbitSectionExtensionStatement.md)). Its scope:
  `G` is a nonarchimedean, locally compact, Hausdorff and σ-compact
  topological group, `P` and `Q` are closed subgroups, `w ∈ G`, and `U` is an
  open subset of `P\G` that contains the `Q`-orbit `cosetOrbit P Q w` of the
  coset `P w⁻¹` and in which this orbit is closed. Then for every smooth
  complex representation `A` of `P`, every compactly supported induced
  function `g` on `Q` from the orbit stabilizer `Q ∩ w P w⁻¹`, with
  coefficients `A` pulled back along conjugation by `w⁻¹` into `P`, extends
  to a compactly supported induced function `f` of `A` from `P` to `G` that
  vanishes outside the preimage of `U` and satisfies `f(w⁻¹q) = g(q)` for
  every `q ∈ Q`. There is no
  admissibility or length condition. It is reachable from graded vanishing,
  from the graded transitions, from induction–Jacquet stability and from
  exactness detection, and not from the reduction or the Bruhat
  decomposition. The graded transitions use it to make restriction onto a
  single orbit surjective:
  `Langlands.Geometric.OpenOrbitSupportPair.restriction_surjective` (module
  `Langlands.Representation.Geometric.OpenSupportOrbitQuotient`) applies it
  to show that restriction from the functions supported in the larger of two
  nested `Q`-invariant open supports, whose difference is the orbit, onto the
  orbit piece is surjective. This gives the identification of the quotient
  of the two support pieces with the orbit piece
  (`OpenOrbitSupportPair.quotientIso`, transported to smooth
  induction by `OpenOrbitSupportPair.smoothQuotientIso` in module
  `Langlands.Representation.Aubert.CorrectedSupportOrbitQuotient`). Through
  it, `Langlands.Aubert.General.CorrectedFiltration.orbitRestriction_surjective`
  and `stepRestriction_surjective` (module `CorrectedGradedReduction`) show
  that the restriction from a step of the corrected support filtration onto
  its orbit is surjective. These three surjectivity results are reachable
  from graded vanishing and from the graded transitions.
- **Character independence.** No reachable constant whose name contains
  `Indep`, `independen` or `Independen` concerns characters of smooth
  representations of `G(k)`; the independence results reached are
  algebraic. They include Mathlib's
  `linearIndependent_monoidHom` (Dedekind: monoid homomorphisms into a
  commutative ring that is an integral domain are linearly independent) and
  its algebra-homomorphism specializations
  `linearIndependent_algHom_toLinearMap` and `linearIndependent_toLinearMap`,
  with integral-domain codomains. They also include the following results on
  rational characters of group schemes:
  - `Langlands.GroupScheme.CharacterUnits.linearIndependent_unit` (module
    `Langlands.GroupScheme.Rational.CharacterUnits`): for an affine group
    scheme `G` over a field `k`, the units of the coordinate algebra `O(G)`
    given by distinct rational characters `G → 𝔾_m` are `k`-linearly
    independent;
  - its group-like element argument
    `Langlands.GroupScheme.CharacterLattice.linearIndepOn_of_comul` (module
    `Langlands.GroupScheme.Rational.CharacterLatticeAlgebra`): nonzero
    elements `a` of a `k`-vector space `O` with `Δ a = a ⊗ a` for a `k`-linear
    map `Δ : O → O ⊗ O` are linearly independent; Mathlib's
    `linearIndepOn_isGroupLikeElem` (group-like elements of a coalgebra over
    an integral domain, torsion-free as a module, are linearly independent)
    is also reachable;
  - the related split-torus weight-space independence
    `Langlands.GroupScheme.RelativeRoot.HomogeneousVectorCoordinates.independent_weightSpaces`
    (module `Langlands.GroupScheme.Rational.VectorCoordinateLieSupport`): for
    an action of a split torus `S` over `k` on an affine group scheme with
    homogeneous vector coordinates, the weight spaces of the action on the
    Lie algebra, indexed by the characters of `S`, are independent
    (`iSupIndep`).

  Each of these is reachable from each of the five theorems of the proof
  term and not from the reduction. The list is not exhaustive: the reachable
  set contains further independence lemmas of the same algebraic kind, for
  example `Langlands.GroupScheme.RelativeRoot.iSupIndep_actionWeightSpace`
  (the same weight-space independence for any split torus acting on an
  affine group scheme locally of finite type over `k`, reachable from graded
  vanishing, from the graded transitions, from induction–Jacquet stability
  and from exactness detection) and
  `Langlands.LieKolchin.iSupIndep_weightSpace` (for a monoid homomorphism
  `ρ` from a monoid into the `k`-linear endomorphisms of a vector space over
  a field `k`, the simultaneous eigenspaces of `ρ` for distinct eigenvalue
  functions are independent; reachable from each of the five theorems).
- **Other results.** Renard VI.3.5,
  `Langlands.CuspidalSupport.rationalWholeCuspidalCategoryDecomposition`
  ([proof](../../CuspidalSupport/RationalWholeCuspidalDecompositionProof.md)),
  is reachable only from induction–Jacquet stability, whose page records its
  use. The rational geometric K0 expansion and second adjointness are not
  used: the modules `RationalGeometricK0Expansion`,
  `Langlands.Representation.Parabolic.SecondAdjointnessProof`,
  `Langlands.Representation.Exponents.LeviSecondAdjointnessStructure`,
  `Langlands.Representation.Exponents.LeviFrobeniusReciprocityProof` and
  `Langlands.Representation.Exponents.LeviUnnormalizedParabolicProof` are not
  imported.

## Sources

The target is the corrected Theorem 3.6 of Anne-Marie Aubert, Erratum to
"Dualité dans le groupe de Grothendieck de la catégorie des représentations
lisses de longueur finie d'un groupe réductif p-adique", Trans. Amer. Math.
Soc. 348 (1996), 4687–4690 (`aubert-1996-duality-erratum`, SHA256
`d76b3ef9ea2310d1a3129da990c1abd6c304027e3e939a5a1f06c666978c145f`),
Théorème, display (∗), printed p. 4687, with `Alg({I})` defined on that page
and the terminal cokernel on p. 4690. It corrects Théorème 3.6 of Aubert,
Trans. Amer. Math. Soc. 347 (1995), 2179–2189 (`aubert-1995-duality`). The
proof route uses the double-coset minimality of D. Ban and C. Jantzen,
Glasnik Mat. 51(71) (2016), 153–163 (`ban-jantzen-2016-duality`),
Section 4, printed pp. 160–162, as described on the pages of graded vanishing
and of the graded transitions. Renard's results are cited from David Renard,
*Représentations des groupes réductifs p-adiques*
(`renard-2026-representations-groupes-reductifs-padiques`). Aubert's
Proposition 3.2 and the original proof of Théorème 3.6 are not used. This
module adds no translation of the literature; the statement's page records
the source correspondence. The target pair and every pair it imports are
unchanged.
