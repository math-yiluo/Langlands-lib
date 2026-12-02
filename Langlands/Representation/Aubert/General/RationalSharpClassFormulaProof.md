# The signed class formula on the actual rational-point families: proof

Module `Langlands.Representation.Aubert.General.RationalSharpClassFormulaProof`,
namespace `Langlands.Aubert.General.RationalPointFamily`.

The theorem `rationalSharpClassFormula` proves exactly the published
proposition `RationalSharpClassFormulaStatement.{u, v}`
(module `RationalSharpConsequenceTargets`,
[statement](RationalSharpConsequenceTargets.md),
[generic target](SharpConsequenceStatements.md)).
The theorem has no hypotheses of its own.

```lean
theorem rationalSharpClassFormula :
    RationalSharpClassFormulaStatement.{u, v}
```

The field universe `u` and the carrier parameter `v` are independent universe
parameters. The module checks with no errors or warnings, and the theorem
uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## What is proved

The statement is proved whole and unapplied, with all of its binders and
premises. Let `k : Type u` be any nonarchimedean local field, of
characteristic zero or positive characteristic. Let `G` be a connected
reductive group scheme over `Spec k` (`hG`), `i : T.toGrp ⟶ G` a maximal split
torus (`hi`) and `ν` a generic cocharacter (`hν`). Give
`G(k) = RationalPoint k G.X` the point topology `pointTopology`, and assume
the instances `LocallyCompactSpace`, `NonarchimedeanGroup` and `T2Space`. The
statement keeps these premises:

- `hStandard : StandardCocharacterStatement.{u}`,
  `hOrder : StandardParabolicOrderStatement.{u}` and
  `hInter : StandardLeviIntersectionStatement.{u}`;
- `hRoots : HasRelativeRootSystem i`;
- the point normalizer and centralizer comparisons `hN` and `hZ`;
- closedness `hU` of every standard unipotent radical `unipotent i ν I` and
  `hM` of every standard Levi `levi i ν I`;
- `hUc`: every `unipotent i ν I` is a limit of compact subgroups.

It quantifies over every linear order on the simple relative roots
`SimpleRoot i ν`, enumerated by `simpleRelativeRootFintype`. The conclusion is
`SharpClassFormulaTarget.{u, u, max (u + 1) v}` on the families
`parabolic i ν`, `levi i ν` and `unipotent i ν`, with the derived arguments
listed on the statement's page and the association
`rootAssociation i ν hN hZ`. It says:

- for every proof `hfl : ∀ J, ParabolicFiniteLength (h J) (hclosed J)`,
  where for each standard `J` the proposition `ParabolicFiniteLength` has four
  conjuncts: normalized
  induction `normalizedInductionFunctor` and normalized Jacquet restriction
  `jacquetFunctor` along the standard decomposition of `J` each preserve
  finite length (`PreservesFiniteLength`), and each sends every short exact
  sequence of finite-length smooth representations to a short exact sequence
  (`PreservesFiniteLengthShortExact`). The unadjusted operator
  `D_G = alternatingOperator … hfl` is built from these proofs: its term
  `alternatingTerm` passes the two conjuncts for induction to `inductionK0`
  and the two for Jacquet restriction to `jacquetK0`, which define the maps
  `i_J` and `r_J` on the exact finite-length Grothendieck groups, and
  `D_G = Σ_J (-1)^{|J|} i_J ∘ r_J`;
- for every standard subset `I` of the simple roots;
- for every smooth complex representation `E` of `G(k)`, with carrier in
  `Type (max (u + 1) v)`, that lies in the actual support category `Alg({I})`
  (`IsInSupportCategory`), has finite length (`hE`), and whose actual terminal
  cokernel `E# = StandardComplex.sharpObject … E I` has finite length (`hE'`);

the identity

```
D_G([E]) = (-1)^{|I|} • [E#]
```

holds in the exact finite-length Grothendieck group
`SmoothRep.FiniteLengthGrothendieckGroup`, with `[·]` given by
`ofRepresentation`. The proof `hfl` stays universally quantified inside the
target.

No hypothesis restricts this scope. The group may be nonsplit,
non-quasi-split or anisotropic, and relative rank zero is included. The
subset `I` may be empty, and the type `SimpleRoot i ν` may itself be empty.
The theorem adds no finite-length, admissibility, finite-generation, endpoint,
compactness, Coxeter, compact-limit, support, exactness or irreducibility
premise to those of the statement. In particular it has no
`StandardParabolicEndpointsStatement` premise and no Coxeter data.

## The Lean proof

The proof is the term

```lean
rationalSharpClassFormula_of_association.{u, v}
  rationalCorrectedGradedVanishing.{u, v}
  rationalSupportCategoryInductionJacquet.{u, v}
  rationalSupportCategoryExactnessDetection.{u, v}
  rationalCuspidalSupportAssociation.{u, v}
```

Lean accepts it with no transport lemma: each of the five theorems is used at
the universes `{u, v}` of its published statement.

### The conditional assembly

`rationalSharpClassFormula_of_association` (module
`RationalSharpClassFormulaInputs`, [page](RationalSharpClassFormulaInputs.md))
concludes `RationalSharpClassFormulaStatement.{u, v}` from
`RationalCorrectedGradedVanishingStatement`,
`RationalSupportCategoryInductionJacquetStatement`,
`RationalSupportCategoryExactnessDetectionStatement` and
`RationalCuspidalSupportAssociationStatement`, all at `{u, v}`. It runs as
follows.

1. Support Jacquet vanishing. The theorem
   `rationalSupportCategoryJacquetVanishing_of_dynamicCompact_and_association`
   (module `RationalJacquetVanishingFromDynamicCompactness`) turns the
   association of cuspidal supports, together with the proved compactness of
   the dynamic-parabolic quotients
   `Langlands.BruhatTits.dynamicParabolicQuotientCompact`, into
   `RationalSupportCategoryJacquetVanishingStatement`: the normalized
   Jacquet module along `K` of a smooth member of `Alg({I})` is a
   subsingleton when no standard `J ⊆ K` has a rational point `n` with
   `rootAssociation i ν hN hZ I J n` and `x ∈ L_J ↔ n⁻¹ x n ∈ L_I` for all
   `x`.
2. Exactness before the terminal degree.
   `rationalSharpClassFormula_of_open` supplies the graded-transition input
   by the proved `rationalCorrectedGradedTransitionStatement`, and
   `rationalSharpClassFormula_of_remaining` supplies the Bruhat input by the
   proved `Langlands.GroupScheme.rationalBruhat`. With the three remaining
   inputs these form `RationalCorrectedExactnessInputs`, and
   `rationalSharpClassFormula_of_inputs` applies
   `rationalIsExactBeforeTerminal_of_inputs` (module
   `RationalCorrectedExactnessReduction`) to get
   `StandardComplex.IsExactBeforeTerminal … E I`: the actual normalized
   complex of `E` is exact in every degree below the terminal degree
   `|S| - |I|`. This is the exactness asserted by Aubert's Théorème 3.6, in
   the corrected form of the erratum, for every smooth `E` in `Alg({I})`.
   `rationalIsExactBeforeTerminal_of_inputs` has no endpoint-statement
   premise and takes no Coxeter data: it builds the finite point Coxeter
   system from `rootSpanPointCoxeterData` and the given relative root
   system.
3. Vanishing beyond the terminal degree. `jacquet_subsingleton_of_card_lt`,
   with the label-count law `rootAssociation_card_eq`, turns support Jacquet
   vanishing into `Subsingleton (r_K E)` for every `K` with
   `K.card < I.card`.
4. The Euler identity. `SharpClassFormula.class_formula_of_exact` (module
   `SharpClassFormulaReduction`) is applied at universes
   `u, u, max (u + 1) v` to `hfl`, `I`, `E`, `hE`, `hE'` and the results of
   steps 2 and 3. It takes the degree objects of the complex as objects of the
   finite-length category, so the Grothendieck-group relations used are those
   of all short exact sequences of finite-length representations, split or
   not. Write `S` for the set of simple roots, `t = |S| - |I|` for the
   terminal degree and `C_i` for the degree-`i` object of the complex; by
   `degree_class` its class is the sum of the classes `[i_J r_J E]` over the
   `J` with `|S \ J| = i`.
   - `D_G([E]) = Σ_J (-1)^{|J|} [i_J r_J E]` by definition of
     `alternatingOperator`; reindexing by complements and grouping by degree
     (`alternatingOperator_degree_sum`) gives
     `D_G([E]) = Σ_i (-1)^{|S| - i} [C_i]`.
   - For `i > t` the class `[C_i]` vanishes (`degree_class_eq_zero`): each
     term of `C_i` is induced from a Jacquet module along a set of fewer than
     `|I|` roots, which is zero by step 3.
   - The complex is exact below `t` (step 2), so the finite exact Euler
     identity `FiniteExactEuler.signed_descending_class` gives
     `(-1)^{|I|} Σ_{i ≤ t} (-1)^{|S| - i} [C_i] = [coker(C_{t-1} → C_t)]`
     (for `t = 0` the cokernel is `C_0` itself), and `terminal_class`
     identifies this cokernel with `E#`. Equivalently
     `(-1)^{|S| - |I|} [E#] = Σ_{i ≤ t} (-1)^{i} [C_i]`.
   - Hence `D_G([E]) = Σ_{i ≤ t} (-1)^{|S| - i} [C_i] = (-1)^{|I|} [E#]`.

### The four proved inputs

1. `rationalCorrectedGradedVanishing` (module
   `RationalCorrectedGradedVanishingProof`,
   [proof](RationalCorrectedGradedVanishingProof.md)) proves
   `RationalCorrectedGradedVanishingStatement.{u, v}` without hypotheses: for
   `E` in the support category of `L_I`, if the corrected support filtration
   of `r_I(E_J)` changes at a Weyl element `w`, then for every normalizer lift
   `m` of `w⁻¹` there is a standard `K ⊆ J` with `x ∈ L_I ↔ m⁻¹ x m ∈ L_K` for
   all `x`. This is Aubert's erratum, pp. 4688–4689, with the Ban–Jantzen
   double-coset correction.
2. `rationalSupportCategoryInductionJacquet` (module
   `RationalSupportCategoryInductionJacquetProof`,
   [proof](RationalSupportCategoryInductionJacquetProof.md)) proves
   `RationalSupportCategoryInductionJacquetStatement.{u, v}` without
   hypotheses: `i_K r_K` sends every smooth member of `Alg({I})` into
   `Alg({I})` (Renard, Théorème VI.7.2 and Proposition VI.7.3).
3. `rationalSupportCategoryExactnessDetection` (module
   `RationalSupportCategoryExactnessDetection`,
   [proof](RationalSupportCategoryExactnessDetection.md)) proves
   `RationalSupportCategoryExactnessDetectionStatement.{u, v}` without
   hypotheses: a pair of maps `A → B → C` with `B` in `Alg({I})` is exact
   exactly when its images under the normalized Jacquet functors along the
   standard Levis associated to `L_I` are exact (Aubert's erratum, p. 4687).
4. `rationalCuspidalSupportAssociation` (module
   `RationalCuspidalSupportAssociationProof`,
   [proof](RationalCuspidalSupportAssociationProof.md)) proves
   `RationalCuspidalSupportAssociationStatement.{u, v}` without hypotheses:
   two irreducible inside-Levi cuspidal data whose normalized inductions
   share an irreducible subquotient are associated by one rational point
   (Renard, Théorème VI.5.4, (iv) ⇒ (i)).

The corrected Theorem 3.6 statements of `RationalCorrectedTheorem36` and
`CorrectedTheorem36` are not used, and Aubert's Proposition 3.2 is not used.

## Dependency ledger

The ledger was computed from the full closure of the theorem's constants: a
breadth-first search followed every constant occurring in the type or the
value of each constant reached, including the values of theorems. The closure
has 231,566 constants; 6,071 of them come from 529 modules under
`Langlands.Representation`. The closures of the five constituents are:
`rationalSharpClassFormula_of_association` 137,238 constants,
`rationalCorrectedGradedVanishing` 229,178,
`rationalSupportCategoryInductionJacquet` 230,104,
`rationalSupportCategoryExactnessDetection` 228,655 and
`rationalCuspidalSupportAssociation` 228,592. The scan finds dependencies by
name and, for character independence, also by the form of the types (see
that section). It cannot tell whether a proof re-derives an excluded result
without naming or stating it in a recognized form. For each entry the ledger gives one chain of uses found by
the search and, where the scan recorded them, the constituents whose closures
contain it. Below, names inside the namespace `Langlands` are sometimes
written without that prefix.

### Langlands classification

No classification of smooth representations is reached. No module of
`Langlands.Representation.LanglandsClassification` or
`Langlands.Representation.Character` is in the closure, and no constant of a
`Langlands` module whose name contains `LanglandsQuotient`, `Tempered`,
`tempered`, `Zelevinsky` or `Multisegment`. In particular
`LanglandsClassificationStatement`, `langlandsClassificationFromInputs` and
`squareIntegrableLanglandsClassification` are not reached. From
`Langlands.Representation.Classification.SupercuspidalSupport` only the
generic lemmas `SmoothRep.isSubquotient_iff_exists`,
`SmoothRep.IsSubrepresentation.isSubquotient`,
`SmoothRep.IsQuotient.isSubquotient`, `SmoothRep.IsSubquotient.of_iso_right`,
`SmoothRep.hom_hom_injective` and `SmoothRep.hom_hom_surjective` are reached.

The reached constants with "classification" in their names concern algebraic
groups, root data and fields:

- `Langlands.GroupScheme.RelativeRoot.commutativeVectorClassification` and
  its statement and reductions (modules
  `Langlands.GroupScheme.Rational.CommutativeVectorClassificationStatement`,
  `CentralVectorClassificationReduction` and `CentralVectorQuotientProof`):
  over an algebraically closed field, smooth connected commutative unipotent
  affine groups are vector groups in characteristic zero, and smooth
  connected commutative affine groups killed by `p` are vector groups in
  characteristic `p` (Conrad–Gabber–Prasad, Lemma B.1.10). They are used to
  build central stable vector subgroups. These are in all
  five closures; from the assembly the search found the chain
  `rationalSharpClassFormula_of_open`,
  `rationalCorrectedGradedTransitionStatement`,
  `GroupScheme.standardParabolicPointsStatement_proof`,
  `GroupScheme.standardParabolicPointsStatement_of_bruhat_and_rankOneFactorization`,
  `GroupScheme.relativeTitsSystemStatement_of_bruhat_and_rankOneFactorization`,
  `GroupScheme.RootGeneratedCentralizerStructuralPremises.dynamicRootOrderedProduct`,
  `GroupScheme.RelativeRoot.dynamicRootOrderedProduct_of_rayDecomposition`,
  `GroupScheme.RelativeRoot.hasOrderedSemigroupProducts_of_unipotent`,
  `GroupScheme.RelativeRoot.unipotentSemigroupOrderedProduct`,
  `GroupScheme.RelativeRoot.centralStableVectorSubgroup`.
- `Langlands.GroupScheme.localRankOneClassification` (local split-rank-one
  absolutely almost simple simply connected groups),
  `Langlands.GroupScheme.absolutelyAlmostSimpleCartanClassification`,
  `Langlands.LinearAlgebra.finiteCartanClassification` (finite Cartan
  matrices) and `Langlands.GroupScheme.splitHighestWeightClassification`
  (irreducible algebraic representations of split groups by highest weight).
  These are in the four input closures and not in that of the assembly; the
  search found them through
  `CuspidalSupport.rationalWholeCuspidalCategoryDecomposition`,
  `BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence`,
  `Geometry.Building.bruhatTitsAvailability`,
  `Geometry.Building.groupAxiomsExistence`,
  `Geometry.Building.rootValuationBuildingConstruction` and
  `Geometry.Building.affineIwahoriTits`.
- The predicates `Plancherel.RenardCartan.HasSpecialCompactValuationClassification`
  and `Plancherel.RenardCartan.HasSameCompactLeviClassification` on Cartan
  double cosets, in the four input closures, reached through
  `CuspidalSupport.rationalSpecialVertexCompactInputs_of_jointBasis`.
- Mathlib's classification of algebraically closed fields, through its
  private lemma `IsAlgClosed.ringEquiv_of_Cardinal_eq_of_charP`. From the
  input `rationalSupportCategoryInductionJacquet` the search found it through
  `Geometry.Building.integralModelAxioms`,
  `GroupScheme.quasiSplitSteinbergQuotient`,
  `GroupScheme.ClassFunctions.stronglyRegularFibres`,
  `GroupScheme.Dynamic.exists_unipotent_conj_eq_mul` and the Ax–Grothendieck
  theorem `ax_grothendieck_zeroLocus`, whose proof uses the completeness of
  the theory of algebraically closed fields (`FirstOrder.Field.ACF_isComplete`).

### Character independence

No linear independence of characters or of coefficients of smooth
representations is reached: none of `coefficientLinearIndependence`,
`compactCoefficientLinearIndependence` and `finiteFamilyLinearIndependence`,
and no constant whose name contains `CharacterIndependence` or
`characterIndependence`. The modules of `Langlands.Representation.Compact`
that are reached are `Definitions`, `CharZeroAverage`, `FiniteMean`,
`OrbitMeanTranslation`, `ProjectionProof`, `SurjectivityStatement` and
`SurjectivityProof`, on averaging over compact open subgroups.

The character-independence results that are reached are algebraic. They
concern
multiplicative homomorphisms into a domain, group-like elements of a
coalgebra, the units attached to rational characters in the coordinate
algebra of an affine group scheme, and the weight spaces or eigenspaces
belonging to distinct characters or eigenvalues. They also include
exponential sequences `k ↦ ν^k` on `ℕ` with values in a field, with constant
coefficients or, in characteristic zero, polynomial coefficients (see
"Exponential sequences and exponential polynomials" below).

#### Searches by the form of the type

Besides the name search, the closure of the theorem was searched by the form
of the types of its constants. The *conclusion* of a constant is its type
with all leading universal quantifiers and hypotheses removed.

1. Theorems whose conclusion is headed by `LinearIndependent` or
   `LinearIndepOn`: 161.
2. Constants whose type contains `LinearIndependent` or `LinearIndepOn`
   together with `MonoidHom`, `AlgHom`, `RingHom`, `IsGroupLikeElem`,
   `GroupLike`, `AddChar`, `MulChar` or a constant whose name contains
   "haracter", "GroupLike" or "groupLike": 156.
3. Theorems whose conclusion is headed by `iSupIndep`, `sSupIndep`,
   `Finset.SupIndep` or `DirectSum.IsInternal`: 64.
4. Theorems whose conclusion is headed by `Disjoint`, `Pairwise` or
   `Set.PairwiseDisjoint`, kept when their name or a constant of their
   conclusion contains "eight", "igen", "haracter", "Space" or "space": 30.
5. Theorems whose conclusion contains one of the six predicates of searches 1
   and 3 without being headed by one: 183.
6. Theorems whose conclusion is headed by `AlgebraicIndependent`: 25.
7. Theorems with a hypothesis that is an equation, possibly under its own
   universal quantifiers, one side of which contains a `Finset.sum` and a
   power whose exponent contains a variable bound in the statement (a
   quantified variable or a summation index), as in
   `∀ k : ℕ, ∑ i, c i * ν i ^ k = 0`: 17.
8. Theorems whose conclusion is an equation with `0` on one side and which
   have a hypothesis of the form `∀ x, …, a = b`, with at least one
   universal quantifier and a `Finset.sum` or `Finsupp.sum` on one side of
   the equation: 15.

The counts of searches 1 to 6 include auxiliary constants generated by Lean,
such as `_simp` lemmas. Together searches 1 to 6 find 569 constants, and 384
of them lie in the closure of the assembly
`rationalSharpClassFormula_of_association`. None of the 569 lies in a module
of `Langlands.Representation`. Searches 7 and 8 look for independence
statements written as the vanishing of the coefficients of a vanishing sum.
They find 17 and 15 theorems, all outside `Langlands.Representation`. Their
results are described in "Exponential sequences and exponential polynomials"
below. Like the name search, these searches see only the form of a
statement. They do not find an independence stated in another form, such as
the injectivity of a map.

#### Coverage by the zero-detection ledger

The input `rationalSupportCategoryExactnessDetection` is derived from
`rationalSupportCategoryZeroDetection`. The section "Character independence"
of the zero-detection page ([Zero-detection
ledger](RationalSupportCategoryZeroDetection.md)) runs its own six type
searches over the closure of that theorem. It describes the principal
results individually, with their hypotheses, statements, direct users and a
declaration path, and names the others in lists with the parts of its proof
that reach them. Its subsections are "Multiplicative homomorphisms",
"Group-like elements", "Rational characters as units of the coordinate
algebra", "Weight spaces of distinct characters", "Other results of searches 3
to 6" and "Other linear independence results". The exactness-detection page
([page](RationalSupportCategoryExactnessDetection.md)) records that the
exactness reduction itself adds no independence result.

The closure of `rationalSupportCategoryZeroDetection`, computed in the same
way as the closures above, has 228,623 constants. The zero-detection page
reports 228,632 constants for its own computation. Of the 569 constants found
here, 563 lie in the closure computed here, including all 384 that lie in the
closure of the assembly. This is a statement about the intersection of two
closures. It does not mean that the zero-detection page lists all 563
constants, because only some of its searches use the same filters as the
searches here.

- Searches 1 and 3 here have the same form as searches 1 and 3 of the
  zero-detection page. In the closure of `rationalSupportCategoryZeroDetection`
  they find 161 and 61 constants. These are the counts that the zero-detection
  page gives, and that page names each of these constants. Search 3 here finds
  three further constants outside that closure.
- Search 4 here uses a different filter from search 4 of that page. It
  finds 29 constants in that closure, and the zero-detection page names
  each of them. The thirtieth, `Module.End.disjoint_iInf_maxGenEigenspace`,
  lies outside that closure.
- Searches 2, 5 and 6 here differ from the searches with the same numbers
  on that page. Search 6 here looks for algebraic independence, while
  search 6 there looks for graded decompositions. These three searches find
  constants that neither page names. They are listed in "Further results of
  searches 2, 5 and 6" below.
- Searches 7 and 8 have no counterpart on that page. All the theorems they
  find lie in the closure of `rationalSupportCategoryZeroDetection`. Of
  these, the zero-detection page names
  `BruhatTits.RationalPoints.CentralNormKernel.eq_zero_of_sum_mul_pow_eq_zero`
  and `LinearAlgebra.GaloisVectorDescent.coeff_eq_zero_of_sum_eq_zero`,
  among the users of Dedekind's theorem `linearIndependent_monoidHom` and of
  its consequence `linearIndependent_toLinearMap`. It does not name the independence
  of exponential polynomials or the other results of searches 7 and 8. All
  of them are described in "Exponential sequences and exponential
  polynomials" below.

The principal results are listed below. The main theorems of the first four
items, `linearIndependent_monoidHom`, `linearIndepOn_isGroupLikeElem`,
`linearIndep_groupLikeVal`, `CharacterLattice.linearIndepOn_of_comul`,
`CharacterUnits.linearIndependent_unit`,
`CoordinateWeights.cotangentWeightSpace_iSupIndep`,
`HomogeneousVectorCoordinates.independent_weightSpaces` and
`LieKolchin.iSupIndep_weightSpace`, lie in the closures of all five
constituents, including that of the assembly. The chains of uses from the
assembly were found by a breadth-first search.

- **Multiplicative homomorphisms.** Mathlib's `linearIndependent_monoidHom`
  (Dedekind) assumes `MulOneClass G`, `CommRing L` and `IsDomain L`. It
  states that the monoid homomorphisms `G →* L` are linearly independent
  over `L` as functions `G → L`. Its Mathlib consequences
  `linearIndependent_algHom_toLinearMap` and `linearIndependent_toLinearMap`
  state the same for algebra homomorphisms into a commutative domain.
  Its direct users in the closure concern algebraic groups, Galois descent
  and field theory:
  `Algebra.HopfPointIntegralClosure.eq_zero_of_forall_evalUnits_eq_zero`,
  `BruhatTits.RationalPoints.CentralNormKernel.eq_zero_of_sum_mul_pow_eq_zero`
  (over any field `K`, if `∑ i, c i * ν i ^ k = 0` for every `k : ℕ`, with
  finitely many distinct `ν i`, then every `c i` is zero; its scope, proof
  and uses are given under "Exponential sequences and exponential
  polynomials" below),
  `Geometry.Building.SplitTorusUnitDetection.eq_zero_of_evaluateUnits_eq_zero`,
  `GroupScheme.splitTorus.eq_zero_of_evaluateUnits_eq_zero`,
  `CyclicNorm.exists_weightedTrace_ne_zero`,
  `GroupScheme.Descent.galoisFunctions_linearIndependent` (for a field
  extension `L` of `k`, the `k`-automorphisms of `L` are `L`-linearly
  independent as functions `L → L`),
  `GroupScheme.GaloisRingCover.tensorHom_bijective`,
  `GroupScheme.TorusDensity.exists_lev_conjFamily_ne_zero`,
  `GroupScheme.exists_stabilizer_sum_ne_zero`,
  `LinearAlgebra.GaloisFixedBasis.linearIndependent_automorphisms`,
  `groupCohomology.Hilbert90.aux_ne_zero` and the two Mathlib consequences
  above. From the assembly: `BruhatTits.dynamicParabolicQuotientCompact`,
  `GroupScheme.dynamicFlagQuotientExistence`,
  `GroupScheme.reductiveRationalPointDensity`,
  `reductiveRationalPointDensity_of_domination`,
  `reductiveRationalPointDensity_of_domination_of_splitting`,
  `TorusDensity.dense_rationalPoints_of_isSplitTorus_baseChange`,
  `TorusDensity.exists_lev_normFamily_ne_zero`,
  `TorusDensity.exists_lev_conjFamily_ne_zero`, `linearIndependent_monoidHom`.
  It enters through the density of rational points behind the compactness
  of the dynamic-parabolic quotients.
- **Group-like elements.** Mathlib's `linearIndepOn_isGroupLikeElem` assumes
  `CommRing R`, `IsDomain R`, an `R`-coalgebra `A` and
  `Module.IsTorsionFree R A`. It states that the set of group-like elements
  of `A` (`ε a = 1` and `Δ a = a ⊗ a`) is `R`-linearly independent. Its
  indexed form `linearIndep_groupLikeVal` has the same hypotheses. The
  direct users of the first in the closure are `linearIndep_groupLikeVal`,
  `CoalgebraDescent.exists_finite_convolutionDualEquivPi`,
  `CoalgebraDescent.subcoalgebra_groupLike_spanning`,
  `GroupLike.baseChange_bijective`, `GroupLike.domainBaseChange_bijective`,
  `GroupScheme.Diagonalizable.groupLike_mem_of_span_eq_top`, and
  `MonoidAlgebra.isGroupLikeElem_iff_mem_range_single_one` with its additive
  form. Those of the second are
  `MonoidAlgebra.liftGroupLikeBialgHom_injective`, `GroupLike.basisOfSpan`
  and `GroupScheme.Unipotent.groupLikeBasis`. These are statements about
  coalgebras, bialgebras, monoid algebras and diagonalizable group schemes.
  From the
  assembly: `BruhatTits.dynamicParabolicQuotientCompact`,
  `GroupScheme.dynamicFlagQuotientExistence`,
  `reductiveRationalPointDensity`,
  `reductiveRationalPointDensity_of_domination`,
  `GroupScheme.torusFiniteGaloisSplitting`,
  `CoalgebraDescent.separablyClosedGroupLikeSpanning`,
  `groupLike_spanning_descent_of_local_finiteness`,
  `finite_groupLike_spanning_descent`,
  `exists_finite_convolutionDualEquivPi`, `linearIndepOn_isGroupLikeElem`.
  The assembly reaches `linearIndep_groupLikeVal` through
  `dynamicParabolicQuotientCompact`, `dynamicFlagQuotientExistence`,
  `GroupScheme.parabolicSubgroupQuotientProper`, `someBorelQuotientProper`,
  `solvableProperFixedPoint`, `algebraicallyClosedSplitSolvable`,
  `triangularDiagonalKernelGeometry`, `triangularDiagonalSplitting`,
  `Diagonalizable.closedSubgroupPresentation`,
  `MonoidAlgebra.bialgEquivOfSpanGroupLike` and
  `liftGroupLikeBialgHom_injective`.
- **Rational characters as units of the coordinate algebra.**
  `Langlands.GroupScheme.CharacterLattice.linearIndepOn_of_comul` (module
  `Langlands.GroupScheme.Rational.CharacterLatticeAlgebra`) assumes a field
  `k`, a `k`-module `O` and a `k`-linear map `Δ : O → O ⊗[k] O`. It states
  that a set of nonzero vectors `a` with `Δ a = a ⊗ a` is `k`-linearly
  independent. Its only direct user in the closure is
  `Langlands.GroupScheme.CharacterUnits.linearIndependent_unit` (module
  `Langlands.GroupScheme.Rational.CharacterUnits`). That theorem assumes a
  field `k` and an affine group scheme `G` over `Spec k`
  (`IsAffineHom G.X.hom`). It states that the units `unit χ` of the
  coordinate algebra `O(G)` attached to distinct rational characters `χ` of
  `G` are `k`-linearly independent. Its direct users in the closure are
  `CoordinateWeights.exists_characterCoefficient` and
  `MatrixRepresentation.exists_characterCoefficient` (for each character
  `χ`, a `k`-linear functional on the coordinate algebra equal to `1` on the
  unit of `χ` and to `0` on the units of the other characters),
  `SplitTorusQuotientFactor.free_finite` (subgroups of the character group
  of a smooth connected affine group scheme over a field are free of finite
  rank), `SplitTorusQuotientFactor.coordMap_injective` (for a subgroup `L` of
  the character group, the algebra map `k[L] → O(H)` is injective) and
  `GroupScheme.rationalCharacterLattice` (the rational characters of a
  connected reductive group over a field form a free `ℤ`-module of finite
  rank). The assembly reaches these results by two routes.
  - The corrected-transition route. Here `rationalSharpClassFormula_of_open`
    supplies the input `rationalCorrectedGradedTransitionStatement`. The chain
    continues through `GroupScheme.standardParabolicPointsStatement_proof`,
    `standardParabolicPointsStatement_of_bruhat_and_rankOneFactorization`,
    `relativeTitsSystemStatement_of_bruhat_and_rankOneFactorization`,
    `RootGeneratedCentralizerStructuralPremises.dynamicRootOrderedProduct`,
    `RelativeRoot.dynamicRootOrderedProduct_of_rayDecomposition`,
    `RelativeRoot.semigroupRealization`,
    `RelativeRoot.torusActionUnipotence`,
    `TorusUnipotence.isUnipotent_of_actionWeightSpace_zero_eq_bot`,
    `TorusUnipotence.isUnipotent_of_zero_not_mem_cotangentSupport`,
    `CoordinateWeights.coordinateWeightDecomposition`,
    `CoordinateWeights.cotangentWeightSpace_iSupIndep`,
    `CoordinateWeights.exists_characterCoefficient`,
    `CharacterUnits.linearIndependent_unit` and
    `CharacterLattice.linearIndepOn_of_comul`. On this route the
    independence of character units proves that cotangent weight spaces for
    distinct characters are independent (see below). That result enters the
    unipotence criterion `torusActionUnipotence`, which the ordered products
    of root groups in the relative Tits system use.
  - The compactness route: `BruhatTits.dynamicParabolicQuotientCompact`,
    `dynamicFlagQuotientExistence`, `parabolicSubgroupQuotientProper`,
    `someBorelQuotientProper`, `solvableProperFixedPoint`,
    `algebraicallyClosedSplitSolvable`,
    `solvableTorusQuotient_of_kernel_prerequisites`,
    `IsSolvableGroupScheme.triangularTorusQuotient`,
    `IsSplitTorus.exists_fppfQuotient_factor`,
    `SplitTorusQuotientFactor.free_finite`, `linearIndependent_unit`.
- **Weight spaces of distinct characters.** In the closure of the assembly:
  - `Langlands.GroupScheme.CoordinateWeights.cotangentWeightSpace_iSupIndep`
    (module `Langlands.GroupScheme.Rational.CoordinateCotangentIndependence`).
    For a field `k`, an action `b` of a commutative affine group scheme `S`
    over `k` on an affine group scheme `G` over `k`, the eigenspaces of the
    cotangent space of `G` at the identity for distinct characters of `S`
    are independent (`iSupIndep`). It assumes neither finite dimension nor
    splitness, and it applies `exists_characterCoefficient`, hence
    `linearIndependent_unit`. It is reached by the corrected-transition
    route above.
  - `Langlands.GroupScheme.RelativeRoot.HomogeneousVectorCoordinates.independent_weightSpaces`.
    For a split torus `S` acting on a group with homogeneous vector
    coordinates, the weight spaces of the action on the Lie algebra for
    distinct characters are independent. It is reached from
    `RelativeRoot.dynamicRootOrderedProduct_of_rayDecomposition` on the same
    route, through `hasOrderedSemigroupProducts_of_unipotent`,
    `unipotentSemigroupOrderedProduct`,
    `unipotentSemigroupOrderedProduct_of_solvableIntersection`,
    `IsLinearVectorCoordinates.semigroupOrderedProduct`,
    `HomogeneousVectorCoordinates.semigroupOrderedProduct`,
    `weightBlockIndices_partition`, `actionWeightSupport_top` and
    `actionWeightSupport_coordinateSubgroup`.
  - `Langlands.LieKolchin.iSupIndep_weightSpace`. For a monoid
    homomorphism `ρ : A →* Module.End k V` over a field `k`, the
    simultaneous eigenspaces for distinct functions `A → k` are independent.
    The assembly reaches it through the Lie–Kolchin theorem, from
    `standardParabolicPointsStatement_of_bruhat_and_rankOneFactorization`
    through `GroupScheme.standardParabolicEndpoints`,
    `relativeRootNegation`, `connectedReductiveFieldExtensionStatement`,
    `algebraicallyClosedRadicalFieldExtensionStatement`,
    `RadicalFieldExtension.rationalSide`,
    `RadicalFieldExtension.isUnipotent_of_isNilpotent_rationalMatrix`,
    `LieKolchin.exists_common_eigenvector_of_isSolvable` and
    `exists_common_eigenvector_derivedSeries`.

  The other results of search 3 in the closure of the assembly include
  `RelativeRoot.iSupIndep_actionWeightSpace`,
  `GroupScheme.isInternal_weightSpace_of_isSplitTorus`,
  `PointedCoordinateWeights.tensorWeightSpace_iSupIndep` and
  `TorusUnipotence.iSupIndep_regrade`. In the closure of the theorem,
  search 3 finds 64 constants. Of these, 61 lie in the closure of
  `rationalSupportCategoryZeroDetection`. The zero-detection page names
  each of these 61 with its scope; its own search 3 has the same form and
  also finds 61. The other three are the Mathlib lemmas
  `Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo`,
  `Finset.SupIndep.subset` and `Finset.SupIndep.antitone_fun`, described
  under "Results outside the zero-detection closure" below.
- **Other independence results.** The searches also find the linear
  independence of the simple relative roots as characters of the maximal
  split torus. They are independent over `ℚ` after extending scalars
  (`GroupScheme.HasRelativeRootSystem.linearIndependent_simpleRelativeRoots`)
  and over `ℤ` in the character lattice when standard cocharacters exist
  (`GroupScheme.linearIndependent_simpleRelativeRoots_of_standardCocharacter_exists`).
  It also finds the algebraic independence of primitive coordinates of a
  bialgebra over a field of characteristic `p` whose Laurent encodings are
  Frobenius-independent
  (`GroupScheme.PrimitivePolynomial.algebraicIndependent_of_frobIndep_encoding`).
  The second is reached from the assembly through
  `rationalSharpClassFormula_of_remaining` and `GroupScheme.rationalBruhat`,
  in the split-unipotence argument for groups of prime exponent.

#### Exponential sequences and exponential polynomials

For a field `K` and `ν ∈ K`, the sequence `k ↦ ν^k` is the monoid
homomorphism `powersHom K ν : Multiplicative ℕ →* K`, a character of the
additive monoid `ℕ`. The results below state the independence of such
sequences. They are algebraic statements about sequences with values in a
field, not statements about characters of smooth representations of
`G(k)`. They are proved in the modules
`Langlands.BruhatTits.RationalPoints.CentralNormKernel.ExponentialPolynomial`
and `CentralNormKernel.Laurent`. Below, `CentralNormKernel.…` abbreviates
the namespace `Langlands.BruhatTits.RationalPoints.CentralNormKernel`.

- `CentralNormKernel.eq_zero_of_sum_mul_pow_eq_zero` (Vandermonde
  independence) assumes a field `K`, a finite index type `ι`
  (`Fintype ι`), an injective `ν : ι → K` and coefficients `c : ι → K`. If
  `∑ i, c i * ν i ^ k = 0` for every `k : ℕ`, then `c i = 0` for every `i`.
  It assumes no condition on the characteristic and does not require
  `ν i ≠ 0`. The proof composes Dedekind's `linearIndependent_monoidHom`,
  for monoid homomorphisms `Multiplicative ℕ →* K`, with the injective map
  `i ↦ powersHom K (ν i)`. It then reads off the coefficients with
  `Fintype.linearIndependent_iff`.
- `CentralNormKernel.eq_zero_of_sum_pow_mul_eval_eq_zero` (independence of
  exponential polynomials) assumes a field `K` of characteristic zero
  (`CharZero K`), a finite index type `ι`, an injective `ν : ι → K` with
  `ν i ≠ 0` for every `i`, and polynomials `Q : ι → K[X]`. If
  `∑ i, ν i ^ k * (Q i).eval (k : K) = 0` for every `k : ℕ`, then every
  `Q i` is the zero polynomial. Equivalently, the sequences `k ↦ k^d ν_i^k`
  are linearly independent over `K`. The theorem is a case of
  `eq_zero_of_sum_pow_mul_eval_eq_zero_of_le`, which has the same
  hypotheses and a bound `N` on the total size, the sum of
  `natDegree (Q i) + 1` over the nonzero `Q i`. That lemma is proved by
  induction on `N`, without Dedekind's theorem. In the induction step choose
  `j` with `Q j ≠ 0` and apply the difference operator
  `a(k) ↦ a(k + 1) − ν_j a(k)`. It replaces `Q i` by
  `Q'_i = ν_i Q_i(X + 1) − ν_j Q_i` (through `Polynomial.taylor 1`), and the
  new sum still vanishes for every `k`. No `Q'_i` has larger degree than
  `Q_i`, and `Q'_j = ν_j (Q_j(X + 1) − Q_j)` has smaller degree than `Q_j`.
  So the total size drops, and the induction hypothesis gives `Q' = 0`.
  Comparing leading coefficients in `ν_i Q_i(X + 1) = ν_j Q_i` gives
  `ν_i = ν_j` unless `Q_i = 0`, so `Q_i = 0` for `i ≠ j`. Then
  `ν_j^k Q_j(k) = 0` for every `k`. Since `ν_j ≠ 0` and the natural numbers
  are distinct in characteristic zero, `Q_j` has infinitely many roots, so
  `Q_j = 0`, a contradiction.
- The finite-set forms (module `CentralNormKernel.Laurent`), in which the
  distinct bases are the elements of a finite set `V : Finset K`. Over any
  field, `eq_zero_of_finset_sum_mul_pow_eq_zero V d` states that if
  `∑ v ∈ V, d v * v ^ k = 0` for every `k : ℕ`, then `d v = 0` for `v ∈ V`.
  `eq_zero_of_finset_sum_pow_mul_eval_eq_zero V R` assumes `CharZero K`,
  `v ≠ 0` for `v ∈ V` and `R : K → K[X]`. It states that if
  `∑ v ∈ V, v ^ k * (R v).eval (k : K) = 0` for every `k`, then `R v = 0`
  for `v ∈ V`. They apply the two theorems above to the elements of `V`.
- The grouping lemmas (same module) allow repeated bases.
  `sum_mul_eq_zero_of_pow` assumes a field `K`, a finite set `S` of
  indices, `c g : A → K` and `q : ℕ` such that `x ↦ x ^ q` is injective on
  `K`. If `∑ a ∈ S, c a * (g a ^ q) ^ k = 0` for every `k : ℕ`, then
  `∑ a ∈ S, c a * g a = 0`. It groups the terms by the value of `g a ^ q`,
  which by injectivity is the same as grouping by the value of `g a`. It
  then applies `eq_zero_of_finset_sum_mul_pow_eq_zero`.
  `sum_mul_eval_eq_zero` assumes `CharZero K`, `g a ≠ 0` for every `a` and
  `Q : A → K[X]`. If `∑ a ∈ S, g a ^ k * (Q a).eval (k : K) = 0` for every
  `k : ℕ`, then `∑ a ∈ S, g a * (Q a).eval τ = 0` for every `τ ∈ K`. It
  groups the terms by the value of `g a` and applies
  `eq_zero_of_finset_sum_pow_mul_eval_eq_zero`.

These results are used for the Jordan decomposition of central points.
`CentralNormKernel.exists_central_unipotent_decomposition` (module
`CentralNormKernel.CentralJordan`) assumes a field `K`, a group scheme `G`
over `Spec K` whose underlying scheme is affine, a matrix representation
`ρ : MatrixRepresentation G N` with `N` finite whose underlying morphism is
a closed immersion, and supplied spectral data
`D : SpectralData K (CentralAlgebra ρ)`. Here `CentralAlgebra ρ` is the
`K`-subalgebra of matrices generated by the matrices `ρ(z)` of the points
`z` of the scheme-theoretic centre, that is,
`z ∈ (center G).carrier (Over.mk (𝟙 _))` for the centre subgroup functor
evaluated at the identity test object. The data `D` (structure
`CentralNormKernel.SpectralData`, module `CentralNormKernel.Decomposition`)
consist of a complete family of nonzero orthogonal idempotents `e i` of this
algebra and `K`-algebra maps `χ i : CentralAlgebra ρ → K` such that
`(x − χ i x) e i` is nilpotent for every `x`. Such data need not exist over
a field that is not algebraically closed. For example, in the regular
embedding of `Res_{ℚ(i)/ℚ} G_m` the matrix of multiplication by `i` has
characteristic polynomial `X² + 1`, so there is no algebra map to `ℚ`. For
a point `z` of the scheme-theoretic centre the theorem gives a point `u` of
the scheme-theoretic centre with `ρ(u) − 1` nilpotent and
`ρ(z) = s(λ) ρ(u)`. Here `λ i = χ i (ρ(z))` are the block eigenvalues of `z`
given by `D`, and `s(λ) = ∑ λ i e i` is the block-scalar matrix
(`semisimpleMatrix D hz`). The key step is that `s(λ)` kills the kernel of
the coordinate pullback, so that it is the matrix of a rational point. The
proof of this step splits on the characteristic of `K` (`CharP.exists'`),
so both branches lie in the closure. Both branch lemmas take the same data
`D`.

- Characteristic zero. `classify_semisimpleMatrix_eq_zero_of_charZero`
  applies `classify_diagHom_eq_zero_of_unipotent`. Let `f` be in the
  kernel. Then `f(s(λ)^k u^k) = 0` for every `k`, since
  `s(λ)^k u^k = ρ(z^k)`. With `N = u − 1` nilpotent,
  `u^k = ∑_{i ≤ m} binom(k, i) N^i` is the value at `τ = k` of a polynomial
  matrix `U(τ)` with `U(0) = 1`. Expanding `f(s(t) U(τ))` in Laurent
  monomials `t^a` with polynomial coefficients `Q_a(τ)` gives
  `∑_a (λ^a)^k Q_a(k) = 0` for every `k`. Then `sum_mul_eval_eq_zero` at
  `τ = 0` gives `f(s(λ)) = 0`. This branch uses
  `eq_zero_of_finset_sum_pow_mul_eval_eq_zero`,
  `eq_zero_of_sum_pow_mul_eval_eq_zero` and
  `eq_zero_of_sum_pow_mul_eval_eq_zero_of_le`.
- Characteristic `p`. `classify_semisimpleMatrix_eq_zero_of_charP` applies
  `classify_diagHom_eq_zero_of_pow` with `q = p^k`, where `u^{p^k} = 1`.
  Then `s(λ^q)^{k'} = ρ(z^{q k'})` kills the kernel for every `k'`. The
  Frobenius power `x ↦ x^q` is injective, and the Laurent expansion of
  `f(s(t))` with `sum_mul_eq_zero_of_pow` gives `f(s(λ)) = 0`. This branch
  uses `eq_zero_of_finset_sum_mul_pow_eq_zero`,
  `eq_zero_of_sum_mul_pow_eq_zero` and, through it,
  `linearIndependent_monoidHom`.

The decomposition is used by `CentralNormKernel.exists_entry_bound` (module
`CentralNormKernel.Bound`). It assumes a nonarchimedean local field `F`, a
group scheme `M` over `Spec F` whose structure morphism is affine and
locally of finite type, a matrix representation `ρ` of `M` whose underlying
morphism is a closed immersion, and the hypothesis of trivial unipotent
radical over an algebraic closure `F̄` of `F`
(`HasTrivialUnipotentRadical (closureGroup M)`). It bounds the matrix
entries of the points of `M(F)` in the scheme centre and in the rational
common norm kernel. Its proof base-changes `M` and `ρ` to `F̄`
(`closureGroup M`, `closureRep ρ`). It obtains the data
`D : SpectralData F̄ (CentralAlgebra (closureRep ρ))` from
`CentralNormKernel.nonempty_spectralData` (module
`CentralNormKernel.Decomposition`), which assumes an algebraically closed
field and a commutative algebra finite-dimensional over it. With this `D` it
applies the decomposition to the image in `M(F̄)` of each point `z` of the
intersection, which lies in the scheme-theoretic centre of the base change
(`closurePoint_mem_center`). The unipotent factors `u` lie in the finite set
of central points with unipotent matrix (`finite_centralUnipotent`, whose
proof also takes its spectral data from `nonempty_spectralData`). The
bound is a finite sum of spectral norms of the entries of `e i ρ(u)`. The
field `F̄` has the characteristic of `F`, so the characteristic split above
takes the branch of `F`.
`BruhatTits.RationalPoints.centralNormKernelCompactness` proves
`CentralNormKernelCompactnessStatement` (module
`BruhatTits.RationalPoints.SmoothRealStructureStatement`). For every
nonarchimedean local field `F` and every connected reductive group scheme
`M` over `F`, the intersection of the scheme-centre points
`schemeCenterPoints M` with the rational common norm kernel is compact in
the canonical rational-point topology `rationalPointTopology F M.X`. Its
proof takes a closed linear embedding from `affineLinearEmbeddingStatement`
and the trivial geometric unipotent radical from the connected reductive
hypothesis, and applies `exists_entry_bound` to the points and to their
inverses. From the input
`rationalSupportCategoryInductionJacquet` the search found the chain
`CuspidalSupport.rationalWholeCuspidalCategoryDecomposition`,
`CuspidalSupport.rationalNormKernelFixedLevelFiniteness`,
`CuspidalSupport.rationalNormKernelUniformSupport`,
`CuspidalSupport.rationalNormKernelUniformSupport_of_joint`,
`Aubert.General.RationalPointFamily.NormKernelUniformSupportGeometry.hasUniformSupport`,
`RationalPointFamily.NormKernelCompressionLevel.hasUniformSupport_of_centralCartanCover`,
`NormKernelCompressionLevel.sandwichOfCentralCartanCover`,
`NormKernelCompressionLevel.nonempty_sandwich_of_centralCartanCover`,
`Plancherel.exists_rationalNormKernel_residual_cover`,
`Plancherel.isCompact_rationalCommonNormKernel_inf_center`,
`centralNormKernelCompactness`, `CentralNormKernel.exists_entry_bound`,
`exists_central_unipotent_decomposition`. It continues through
`classify_semisimpleMatrix_eq_zero_of_charZero`,
`classify_diagHom_eq_zero_of_unipotent`, `sum_mul_eval_eq_zero`,
`eq_zero_of_finset_sum_pow_mul_eval_eq_zero`,
`eq_zero_of_sum_pow_mul_eval_eq_zero` and
`eq_zero_of_sum_pow_mul_eval_eq_zero_of_le` in characteristic zero. In
characteristic `p` it continues through
`classify_semisimpleMatrix_eq_zero_of_charP`,
`classify_diagHom_eq_zero_of_pow`, `sum_mul_eq_zero_of_pow`,
`eq_zero_of_finset_sum_mul_pow_eq_zero` and
`eq_zero_of_sum_mul_pow_eq_zero`. The compactness thus enters the uniform
support of norm-kernel coefficients in the decomposition of the cuspidal
category. Every declaration of this chain from `centralNormKernelCompactness`
on lies in the closures of the four inputs and of
`rationalSupportCategoryZeroDetection`. None lies in the closure of the
assembly.

Searches 7 and 8 both find the seven theorems
`eq_zero_of_sum_mul_pow_eq_zero`, `eq_zero_of_sum_pow_mul_eval_eq_zero`,
`eq_zero_of_sum_pow_mul_eval_eq_zero_of_le`,
`eq_zero_of_finset_sum_mul_pow_eq_zero`,
`eq_zero_of_finset_sum_pow_mul_eval_eq_zero`, `sum_mul_eq_zero_of_pow` and
`sum_mul_eval_eq_zero`. Their other results follow, with the closures
containing them. Apart from a Dedekind theorem for field automorphisms, none
states an independence of characters.

- Search 7, ten further theorems.
  - `Algebra.GradedHopf.eq_zero_of_sum_smul_pow_eq_zero` (module
    `Algebra.GradedHopf.PolynomialFrobenius`) works over a field `k` of
    characteristic `p`. Let `b_1, …, b_r` be `p`-independent, that is,
    linearly independent over the subfield of `p`-th powers
    (`∑ b_j c_j^p = 0` forces all `c_j = 0`). If `∑_j b_j • h_j^p = 0` for
    polynomials `h_j`, then all `h_j = 0`.
  - `GroupScheme.Lie.isGeometricallySemisimpleMatrix_primePower_of_relation`
    works in characteristic `p`. A relation `∑_{i ∈ s} c_i M^{p^i} = 0`
    whose first coefficient `c_m` is nonzero makes `M^{p^m}` geometrically
    semisimple.
  - `Grassmannian.FlagLocus.digits_eq` states that base-`b` expansions with
    digits below `b` are unique.
  - `GroupScheme.Unipotent.exists_degree_reducing_polynomialShear` and
    `GroupScheme.Unipotent.natDegree_sum_comp_power_lt` (module
    `GroupScheme.Unipotent.AdditiveKernelCurve`) concern additive
    polynomials `f_i` whose degrees are powers of the exponential
    characteristic. If `∑ lead(f_i) b_i^{deg f_i} = 0`, a triangular
    additive change of variables lowers a degree.
  - `ClassFieldTheory.Local.UnramifiedBaseChange.cyclicH2NormEquiv_H2π_of_sum`,
    the private lemma `ClassFieldTheory.Local.spectralInvariant_H2π_of_sum`,
    `Cohomology.CyclicH2.cocycleSumComparison_of_chainMap` and
    `Cohomology.CyclicH2.comparisonCochainMap_f_two` compute classes of
    2-cocycles of cyclic groups from sums `∑_i c(σ^i, σ)`.
  - Mathlib's private lemma `NNReal.inner_le_Lp_mul_Lp_of_norm_eq_zero` is
    the degenerate case `∑ f_i^p = 0` of Hölder's inequality.

  The first three lie in the closures of all five constituents. The
  other seven lie in the closures of the four inputs and not in that of
  the assembly.
- Search 8, eight further theorems.
  - `Algebra.IdealTensorRelation.relations_of_isLocalizedModule` and
    `Algebra.LocalApproximationFlatnessDescentProof.transition_of_generators`
    concern relations `∑_k g_k ⊗ x_k = 0` for generators `g_k` of an ideal.
    These relations descend along localization or follow from the relations
    of generators, for flatness and Tor arguments.
  - `Algebra.PTorsionHopf.prod_apply_eq_zero` gives a criterion for an
    element `g` of a Hopf algebra `A` over `k` to be killed by all products
    of `m + 1` elements of the augmentation ideal of the convolution dual
    `A →ₗ[k] k`.
  - `Algebra.PolynomialCocycle.coeff_tors` reads off a torsion identity
    of a polynomial cocycle coefficientwise.
  - `Geometry.Building.AffineRootSystem.IsAffineRootSystemWithRankZero.abs_mem_leftKernel`,
    `chamberCartanMatrix_eq_zero_of_nonneg_leftKernel` and
    `sum_smul_linear_eq_zero_of_leftKernel` concern left-kernel vectors of
    the Cartan matrix of a chamber of an affine root system.
  - `LinearAlgebra.GaloisVectorDescent.coeff_eq_zero_of_sum_eq_zero` is
    Dedekind independence for automorphisms. Let `H` be a finite subgroup
    of the `k`-algebra automorphisms of a field `L`. If
    `∑_{σ ∈ H} g σ · σ(a) = 0` for every `a ∈ L`, then every `g σ` is zero.
    It is proved from `linearIndependent_toLinearMap`. The zero-detection
    page names it among the users of that theorem that are reached through
    the joint basis. It concerns automorphisms of a field, not
    representations of `G(k)`.

  The first four lie in the closures of all five constituents. The last
  four lie in the closures of the four inputs and not in that of the
  assembly.

In this subsection, Library names are written without the prefix
`Langlands.`; `NNReal.…` is a Mathlib declaration.

#### Results outside the zero-detection closure

Six of the constants found by searches 1 to 6 are not in the closure of
`rationalSupportCategoryZeroDetection`. All six are Mathlib lemmas. They lie
in the closure of `rationalSupportCategoryInductionJacquet` and in no other
constituent's.

- `Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo` (module
  `Mathlib.LinearAlgebra.Eigenspace.Pi`), with two auxiliary `_simp` lemmas
  of its proof. Let `R` be a commutative ring that is a domain and `M` a
  torsion-free `R`-module (`Module.IsTorsionFree R M`). Let `f : ι → End R M`
  be a family such that each `f i` maps every maximal generalized eigenspace
  of each `f j` into itself. Then the simultaneous maximal generalized
  eigenspaces `⨅ i, (f i).maxGenEigenspace (χ i)`, for distinct
  `χ : ι → R`, are independent (`iSupIndep`).
- `Module.End.disjoint_iInf_maxGenEigenspace`, in the same setting without
  the mapping hypothesis. For `χ₁ ≠ χ₂` the two simultaneous maximal
  generalized eigenspaces are disjoint. Its only user in the closure is the
  previous lemma.
- `Finset.SupIndep.subset` and `Finset.SupIndep.antitone_fun`. These are
  order-theoretic: independence of a family over a finite set passes to
  subsets and to smaller families. They are reached through
  `Submodule.inf_iSup_genEigenspace` and
  `LinearMap.ker_noncommProd_eq_of_supIndep_ker`.

The only direct user of the first lemma in the closure is
`Langlands.CommutingDimension.commuting_dimension` (module
`Langlands.Algebra.CommutingDimensionPrimary`). For pairwise commuting
endomorphisms `a_1, …, a_l` of a finite-dimensional vector space `V` over an
algebraically closed field `K`, it bounds the dimension of the subalgebra
they generate by `(dim V)^{dimensionExponent l}`. The chain from the input is
`rationalSupportCategoryInductionJacquet`,
`CuspidalSupport.rationalWholeCuspidalCategoryDecomposition`,
`rationalNormKernelFixedLevelFiniteness`,
`rationalNormKernelUniformSupport`,
`rationalNormKernelUniformSupport_of_joint`,
`NormKernelUniformSupportGeometry.hasUniformSupport`,
`NormKernelCompressionLevel.hasUniformSupport_of_centralCartanCover`,
`CompactCoefficientClass.hasUniformFixedLevelCoefficientSupport_of_sandwich`,
`sandwichSimpleModuleDimensionBound`,
`CommutingDimension.commuting_dimension_nat`, `commuting_dimension`. These
lemmas concern eigenvalues of commuting linear endomorphisms. They are not
statements about characters of representations.

#### Further results of searches 2, 5 and 6

Some constants found by searches 2, 5 and 6 are named neither on this page
nor on the zero-detection page. Each auxiliary constant is counted here with
the declaration it belongs to. Counted this way, the constants come from 217
declarations, 127 of Mathlib and 90 of the Library. All the constants lie
in the closure of `rationalSupportCategoryZeroDetection`. For 152 of the
declarations, some of the constants lie in the closure of the assembly.
Searches 1 and 3 find none of them, so none has
a conclusion headed by `LinearIndependent`, `LinearIndepOn`, `iSupIndep`,
`sSupIndep`, `Finset.SupIndep` or `DirectSum.IsInternal`.

- Mathlib, search 6 (17 declarations): algebraic independence and
  transcendence bases. `AlgebraicIndependent.adjoin_of_disjoint`,
  `AlgebraicIndependent.aevalEquivField`,
  `AlgebraicIndependent.extendScalars`,
  `AlgebraicIndependent.indepMatroid`, `AlgebraicIndependent.sumElim`,
  `AlgebraicIndependent.sumElim_comp`,
  `AlgebraicIndependent.sumElim_of_tower`,
  `AlgebraicIndependent.to_subtype_range`,
  `IsAlgClosed.equivOfTranscendenceBasis`,
  `MvPolynomial.algebraicIndependent_X`,
  `MvPolynomial.algebraicIndependent_polynomial_aeval_X`,
  `algebraicIndependent_iUnion_of_directed`,
  `algebraicIndependent_of_finite`, `algebraicIndependent_of_finite_type`,
  `algebraicIndependent_of_finite_type'`,
  `algebraicIndependent_of_set_of_finite` and
  `algebraicIndependent_sUnion_of_directed`.
- Mathlib, searches 2 and 5 (110 declarations): general linear algebra over
  rings and fields. They comprise equivalent forms of linear independence
  and dependence, such as `linearIndependent_iff`, `linearIndepOn_iff`,
  `Fintype.linearIndependent_iff`, `not_linearIndependent_iff` and
  `linearIndependent_iff_ker`. They also comprise its behaviour under linear
  maps, equivalences, scalar extension and localization, such as
  `LinearMap.linearIndependent_iff`, `linearIndependent_equiv`,
  `LinearIndependent.algebraMap_comp_iff`,
  `LinearIndependent.iff_fractionRing` and
  `IsLocalizedModule.linearIndependent_lift`. Further families are the
  existence of independent families and its relation to rank, such as
  `exists_linearIndependent`, `exists_maximal_linearIndepOn`,
  `Module.exists_set_linearIndependent_of_lt_rank`, `Module.le_rank_iff` and
  `Module.rank_def`, and criteria for pairs, such as
  `LinearIndependent.pair_iff` and
  `exists_linearIndependent_pair_of_one_lt_rank`. There are also matrices and
  determinants, such as `Matrix.linearIndependent_rows_iff_isUnit` and
  `Module.Basis.is_basis_iff_det`. The family includes the eight root-pairing lemmas
  `RootPairing.IsReduced.linearIndependent_iff`,
  `RootPairing.baseOf_root_eq_baseOf_coroot_aux`,
  `RootPairing.coxeterWeightIn_eq_four_iff_not_linearIndependent`,
  `RootPairing.coxeterWeight_eq_four_iff_not_linearIndependent`,
  `RootPairing.linearIndepOn_coroot_iff`,
  `RootPairing.linearIndependent_iff_coxeterWeightIn_ne_four`,
  `RootPairing.linearIndependent_iff_coxeterWeight_ne_four` and
  `RootPairing.nsmul_notMem_range_root`. It also includes five results on linear
  disjointness, `IntermediateField.LinearDisjoint.of_basis_left`,
  `Subalgebra.LinearDisjoint.of_basis_left`,
  `Subalgebra.LinearDisjoint.of_basis_left_of_commute`,
  `Subalgebra.LinearDisjoint.of_basis_right` and
  `Subalgebra.LinearDisjoint.mulRightMap_ker_eq_bot_iff_linearIndependent`,
  and one on presentations of algebras,
  `Algebra.PreSubmersivePresentation.isUnit_jacobian_of_linearIndependent_of_span_eq_top`.
  None of these 110 concerns homomorphisms of groups or monoids, group-like
  elements or representations.
- Library, characters (3 declarations). Assume fields `k` and `L` with
  `L` a `k`-algebra, an additive group `M` and a multiplicative map
  `w : Multiplicative M →* L` whose values are `k`-linearly independent.
  Under these hypotheses `GroupScheme.CharacterLattice.isAddTorsionFree`
  states that `M` is torsion-free. Under the same hypotheses
  `GroupScheme.CharacterLattice.finite_of_linearIndepOn` states that every
  `ℤ`-linearly independent subset of `M` is finite when the values of `w`
  lie in a finitely generated `k`-subalgebra of `L`. Both modules are
  `Langlands.GroupScheme.Rational.CharacterLatticeAlgebra`. Both lemmas take
  the independence of characters as a hypothesis and do not prove it.
  `GroupScheme.SignedWeightCharacterBasis.exists_characters_of_decomposition`
  assumes an independent decomposition (`iSupIndep`) of a finite-dimensional
  vector space indexed by characters of a split torus, with sign and
  multiplicity conditions. It produces `ℤ`-linearly independent elements of
  the character lattice that detect cocharacters, with a dimension count.
  The assembly does not reach it.
- Library, roots and cocharacters (75 declarations). In these
  declarations the vectors whose linear independence or dependence is
  stated or assumed are relative roots, simple roots or cocharacters. They
  are taken as elements of the character or cocharacter lattice or of its
  rationalization. Many of them assume the rank-one condition that any two
  relative roots are linearly dependent (`¬ LinearIndependent ℤ ![α, β]`).
  They are
  `Geometry.Building.exists_additiveDepth_of_independent`,
  `GroupScheme.IsSplitTorus.exists_scaled_pairings`,
  `GroupScheme.LeviGluing.centralizer_le_range_of_simple`,
  `GroupScheme.LeviGluing.eq_or_eq_two_smul_of_simple_of_not_linearIndependent`,
  `GroupScheme.LeviGluing.mem_cyclicTail_of_not_linearIndependent`,
  `GroupScheme.LeviGluing.not_linearIndependent_of_latticePairing_leviCocharacter`,
  `GroupScheme.LeviGluing.pairing_relations_of_not_linearIndependent`,
  `GroupScheme.LeviGluing.positiveRoot_eq_pos_nsmul_of_dependent`,
  `GroupScheme.LeviGluing.reflection_mem_positive`,
  `GroupScheme.RelativeRoot.HasOppositeFactorPairs.root_eq_or_twice_of_not_independent`,
  `GroupScheme.RelativeRoot.eq_nsmul_of_not_linearIndependent`,
  `GroupScheme.RelativeRootReflectionData.isReduced_rootDatumOfFiniteWeylImage`,
  `GroupScheme.exists_rootDatum_of_reflectionData_of_finite_weylImage`,
  `GroupScheme.exists_simpleRelativeRootCoord`,
  `GroupScheme.exists_standardCocharacter_of_linearIndependent`,
  `GroupScheme.hasSimpleRootParabolicFactorization_of_orderedRootPoints`,
  `GroupScheme.hasSimpleRootUnipotentFactorization_of_orderedRootPoints`,
  `GroupScheme.pairing_weylAction_pos_of_isRelativeReflection`,
  `GroupScheme.simpleRelativeRootBasisOfLinearIndependent_apply`,
  `GroupScheme.simpleRelativeRoot_mem_indivisiblePositiveRoots`, the seven
  declarations of `GroupScheme.HomogeneousQuotient`
  (`dimension_le_one_of_projectiveFixedPointDimension`,
  `dimension_le_one_of_three_fixedPoints`,
  `finrank_rootTangent_le_one_of_rankOne_curve`,
  `positive_roots_eq_of_rankOne_curve_quotient_of_isConnectedReductive`,
  `positive_roots_eq_of_rankOne_curve_torusCentralizer_of_isConnectedReductive`,
  `rankOneFixedPointSignEmbedding` and
  `regularSignedCurveUnipotentDataOfIsConnectedReductive`), the twenty of
  `GroupScheme.IsConnectedReductive`
  (`card_relativeWeylGroup_le_two_of_rankOne`,
  `card_relativeWeylGroup_le_two_of_rankOne_of_isMaximalTorus`,
  `centralizer_eq_torusCentralizer_of_rankOne`,
  `centralizer_regularNormalizerSymmetrizedCocharacter`,
  `cocharacterAut_normalizerSymmetrizedCocharacter`,
  `cocharacterAut_normalizingAut_sq_eq_one_of_rankOne`,
  `finrank_tangentSubmodule_unipotent_normalizerSymmetrized_eq_neg`,
  `groupHom_normalizerSymmetrizedCocharacter_comp_innerIso`,
  `isGeneric_regularNormalizerSymmetrizedCocharacter`,
  `latticePairing_normalizerSymmetrizedCocharacter`,
  `latticePairing_regularNormalizerSymmetrizedCocharacter`,
  `normalizerSymmetrizedUnipotentTangentEquiv`,
  `positive_roots_eq_of_normalizerSymmetrized_unipotent_finrank_le_one`,
  `positive_roots_eq_of_signed_normalizerSymmetrized_unipotent_finrank_le_one`,
  `rankOneRelativeWeylQuotientSignEmbedding`,
  `rankOneRelativeWeylQuotientSignEmbedding_of_isMaximalTorus`,
  `regularNormalizerSymmetrizedCocharacter_pos`,
  `relativeWeylGroup_sq_eq_one_of_rankOne`,
  `unipotent_normalizerSymmetrizedCocharacter_conj` and
  `weylAction_eq_neg_of_rankOne`), the seven of `GroupScheme.IsSplitTorus`
  (`finrank_relativeRootSpan_eq_one_of_rankOne`,
  `finrank_relativeRootSpan_le_one_of_rankOne`,
  `isRegularCocharacter_of_rankOne`,
  `latticePairing_ne_zero_of_not_linearIndependent`,
  `rankOneRelativeWeylSignEmbedding`,
  `relativeRootSpan_eq_span_singleton_of_rankOne` and
  `relativeWeylAction_eq_one_or_neg_of_rankOne`),
  `GroupScheme.RankOneCentralizerDetection.roots_pairwise_dependent`, the
  five of `GroupScheme.RootReducedness`
  (`exists_cocharacter_pairing_eq_zero`, `neg_mem_roots_of_rankOne`,
  `neg_mem_roots_of_rankOne_algClosed`,
  `not_linearIndependent_of_latticePairing_kernelCocharacter` and
  `not_linearIndependent_of_not_linearIndependent`), and
  `GroupScheme.exists_oppositeFactorPair_of_rankOne`,
  `GroupScheme.finrank_rootTangent_le_one_of_prescribedBorel`,
  `GroupScheme.finrank_rootTangent_le_one_of_rankOne`,
  `GroupScheme.latticePairing_ne_zero_of_rankOne`,
  `GroupScheme.linearIndependent_pair_baseChange_iff`,
  `GroupScheme.not_meets_oppositeWeightSpaces_of_rankOneBorelDynamic`,
  `GroupScheme.positive_roots_eq_of_prescribedBorel_of_projectiveFixedPoints`,
  `GroupScheme.prescribedBorelDynamicCurveData`,
  `GroupScheme.prescribedBorelProjectiveCurveData`,
  `GroupScheme.prescribedBorelSignedParabolic`,
  `GroupScheme.rankOne_centralizer_isRepresentedBy`,
  `GroupScheme.rankOne_exists_oppositeRootGroup`,
  `GroupScheme.rankOne_rootTangent_le_one_of_projectiveBorelInputs`,
  `GroupScheme.roots_pairwise_dependent_baseChange_iff` and
  `GroupScheme.toRat_mem_span_singleton_of_dependent`.
- Library, commutative algebra (12 declarations). Here the independent
  vectors are elements of modules over rings or residue fields, such as
  differentials or fibre coordinates. The declarations are
  `AlgebraicGeometry.FiniteLocallyFreeQuotient.QuotFLF.exists_forall_linearIndependent`,
  `AlgebraicGeometry.SmoothRelationGoodPoint.exists_coordinates`,
  `AlgebraicGeometry.SmoothRelationGoodPoint.formallyEtale_mvPolynomial`,
  `AlgebraicGeometry.SmoothRelationGoodPoint.formallyEtale_mvPolynomial_of_eq`,
  `GroupScheme.IntegralModel.Smoothening.Termination.coeff_eq_zero_of_formallySmooth`,
  `GroupScheme.IntegralModel.Smoothening.Termination.eq_zero_of_isHomogeneous`,
  and two results on the augmentation ideal `I` of a commutative Hopf
  algebra over a field `K`.
  `HopfAlgebra.exists_fin_lift_basis_ker_counitAlgHom_sq_of_finiteType`
  states that, for a Hopf algebra of finite type, finitely many elements of
  `I` have classes forming a basis of `I/I²`.
  `HopfAlgebra.mul_not_mem_ker_counitAlgHom_pow_succ_of_lift_basis_charZero`
  states that, in characteristic zero and given such elements, if
  `x ∈ I^m \ I^{m+1}` and `y ∈ I^n \ I^{n+1}` then `x * y ∉ I^{m+n+1}`.
  The list ends with the four constants of their proofs in the namespace
  `P2MW`:
  `P2MW.S_HopfAlgebra_exists_fin_lift_basis_ker_counitAlgHom_sq_of_finiteType.solution`,
  `P2MW.S_HopfAlgebra_mul_not_mem_ker_counitAlgHom_pow_succ_of_lift_basis_charZero.solution`,
  `P2MW.S_HopfAlgebra_mul_not_mem_ker_counitAlgHom_pow_succ_of_lift_basis_charZero.CartierHopf.kwCartier68e_aeval_homogeneous_not_mem_augIdeal_pow_succ`
  and
  `P2MW.S_HopfAlgebra_mul_not_mem_ker_counitAlgHom_pow_succ_of_lift_basis_charZero.CartierHopf.kwCartier68e_mul_not_mem_pow_of_not_mem_pow`.

In the Library names of this subsection the prefix `Langlands.` is omitted;
`HopfAlgebra.…` and `P2MW.…` are Library declarations outside that
namespace.

### Geometric lemma (Renard VI.5.1)

The theorem reaches the geometric analysis of Jacquet restriction after
parabolic induction by two routes. Through the inputs, the extraction route
reaches the full geometric lemma, with its ordered support filtration, its
natural normalized grade comparison and the closed-subgroup Mackey
filtration. Through the assembly itself, the corrected-transition route
reaches the calculation for a single cell between two open supports. It has
two factors: the restriction `R_s` of functions to the cell, and the
normalized orbit Jacquet comparison `Θ_s` of the resulting orbit piece with
`Ad(m)(r_K E)`. This is the single-cell Jacquet calculation of Aubert's
erratum, pp. 4688–4689, in the double-coset form of Ban–Jantzen, (4.1),
p. 160. The page of the input `rationalCorrectedGradedVanishing`
([Corrected graded vanishing ledger](RationalCorrectedGradedVanishingProof.md),
its section "Geometric lemma (Renard VI.5.1)") records the scopes of
several of these declarations. On the corrected-transition route it covers
the restriction `R_s` only. The comparison `Θ_s` is in the closure of the
assembly and in none of the four input closures. All of these declarations
are restated below with the chains found here.
None of the declarations below has an admissibility or length condition.

#### The extraction route

`Langlands.Aubert.General.RationalPointFamily.exists_pointInducedJacquetGeometricFiltration`
(module `RationalInducedJacquetGeometricFiltration`,
[page](RationalInducedJacquetGeometricFiltration.md)) is reached in the four
input closures and not in that of the assembly. Its direct users are
`rationalCuspidalExtractionInputs_of_wholeStatement` and
`rationalCuspidalExtractionInputs_of_specialVertexInputs`. The search found
the chain `rationalSupportCategoryInductionJacquet`,
`rationalSupportCategoryDecomposition`,
`rationalSupportCategoryDecomposition_of_wholeStatement`,
`rationalCuspidalExtractionInputs_of_wholeStatement`,
`exists_pointInducedJacquetGeometricFiltration`. The theorem concerns a
connected reductive group `G` over a nonarchimedean local field `k` with a
maximal split torus and a generic cocharacter. Its displayed rational
structural premises are the point normalizer and centralizer comparisons,
`StandardCocharacterStatement`, `StandardLeviIntersectionStatement`, a
relative root system, closed standard Levi subgroups and unipotent radicals,
and a locally compact Hausdorff nonarchimedean point topology. Under them it
supplies an actual point Coxeter system with the root-length comparison and
`PointInducedJacquetGeometricFiltration`. For all `I`, `J` and every smooth
complex representation `σ` of `M_I`, this gives a finite filtration of
`r_J i_I σ` for the actual standard parabolics. Its grades are isomorphic to
the images of `σ` under `geometricTermFunctor` at lifts of the minimal
representatives of the double cosets of the Weyl group. Its proof
`pointInducedJacquetGeometricFiltration_of_leviWeyl` reaches the following
declarations.

- The construction. `pointGeometricObjectFiltrationOfEpsilonBalance`
  (module `RationalGeometricObjectFiltrationConstruction`) builds the
  filtration of `r_I i_J σ` for every smooth complex `σ` of `M_J`. Its
  hypotheses are the following. The field `k` is a nonarchimedean local
  field, `G` is connected reductive with a maximal split torus and a
  generic cocharacter, and `StandardCocharacterStatement` holds. The point
  normalizer and centralizer comparisons hold, and the point topology is
  locally compact, Hausdorff and nonarchimedean. The Weyl group and the set
  of simple roots are finite. It is given a supplied finite actual point
  Coxeter system (`ActualCoxeterSystem (torusPoints i) C`) and the
  standard-Levi Weyl identification `actualLeviWeylIdentification` for it.
  The standard Levi subgroups and unipotent radicals are closed, and
  `StandardLeviIntersectionStatement` holds. It also assumes the
  root-length comparison `RootLengthComparison` and the positive
  simple-reflection comparison `PositiveSimpleReflectionComparison` for the
  supplied Coxeter system. Finally, the Haar balance premise
  `geometricEpsilonOne · geometricEpsilonTwo = 1` holds at every lift `n`
  of every `w` that is minimal in its double coset `W_I w W_J`.
  `pointInducedJacquetGeometricFiltration_of_leviWeyl` applies it with `I`
  and `J` exchanged. The filtration is the
  ordered support filtration below. Its grades are identified by
  `jacquetSupportGeometricTermIso`.
- The ordered support filtration. `pointMinimalOrbitOrderingIdentityLast`
  (same module) supplies a finite ordering of the `P_I`-orbits on
  `P_J \ G` (a `Langlands.Geometric.OrderedDoubleCosets (P_J) (P_I) (N + 1)`).
  Its representatives are lifts of the minimal double-coset
  representatives `minimalReps I J` of the Weyl group, and the identity
  comes last when `I = J`.
  `Langlands.Aubert.General.jacquetSupportFiltration` (module
  `ParabolicSupportFiltration`) applies to semidirect decompositions
  `P = M ⋉ U` and `Q = L ⋉ V` of subgroups of a locally compact
  nonarchimedean group, with `U` and `V` closed, and any
  `s : OrderedDoubleCosets P Q m`. It filters the functor
  `σ ↦ r_V(i_P σ)`, normalized induction from `M` followed by normalized
  Jacquet restriction to `L`. The steps are the images of the functions
  supported on the initial unions of the orbits.
- The natural normalized grade comparison.
  `jacquetSupportGeometricTermIso` (module `RationalGeometricOrbitTerm`)
  assumes the following data for the standard rational-point families.
  First `StandardCocharacterStatement`, a connected reductive group, a
  maximal split torus, a generic cocharacter and the point normalizer
  comparison. Then semidirect decompositions of `P_I` and `P_J`, closed
  Levi subgroups, unipotent radicals and parabolics, continuous Levi
  projections, and unipotent radicals that are limits of compact subgroups.
  Finally the source and target intersection decompositions at `n` and the
  Haar balance premise at `n`. Let `s` be any ordered cover of `P_J \ G` by
  `P_I`-orbits and `q` an index whose representative is `n`. Then the `q`-th
  grade of `jacquetSupportFiltration` is naturally isomorphic to
  `geometricTermFunctor … I J n`, followed by the forgetful functor to
  representations, on all smooth complex representations of `M_J`. It
  composes `Langlands.Aubert.General.jacquetSupportOrbitIso` with
  `orbitPieceCoinvariantsIso`, `geometricNormalizedCompactSourceRepIso`,
  `geometricNormalizedCompactActualNatIso` and
  `geometricEpsilonCompactTermIso`. The last of these removes the twist by
  the product of the two epsilon corrections, using the balance premise. The
  compactness of `P_J \ G` comes from
  `BruhatTits.dynamicParabolicQuotientCompact`.
- The Haar balance premise. `geometricEpsilon_mul_eq_one` (module
  `RationalGeometricEpsilonBalance`) has the following hypotheses. The
  field `k` is a nonarchimedean local field, and the point topology on
  `G(k)` is locally compact, Hausdorff and nonarchimedean.
  `StandardCocharacterStatement` holds, `G` is connected reductive with a
  maximal split torus and a generic cocharacter, and the point normalizer
  comparison and a relative root system are given. For the two index sets
  `I` and `J` it takes supplied semidirect decompositions
  `dI : P_I = M_I ⋉ U_I` and `dJ : P_J = M_J ⋉ U_J` whose Levi projections
  are continuous. It also assumes that all standard unipotent radicals,
  parabolics and Levi subgroups are closed. It states that the source and
  target epsilon corrections `geometricEpsilonOne` and `geometricEpsilonTwo`,
  formed from `dI` and `dJ`, multiply to `1` for every element `n` of the
  normalizer of the torus points. These corrections are characters with
  values in `ℂˣ` of the common Levi `M_I ∩ n M_J n⁻¹`, built from Haar
  moduli.
  `pointInducedJacquetGeometricFiltration_of_leviWeyl` discharges the
  premise with it.
- Grades as orbit pieces. `Langlands.Aubert.General.inductionSupportOrbitIso`
  and `jacquetSupportOrbitIso` (module `ParabolicSupportFiltration`) assume
  that `G` is locally compact, σ-compact, Hausdorff and nonarchimedean, `P`
  and `Q` are closed, `P \ G` is compact and the Levi projection of `P` is
  continuous. They apply to any ordered orbit cover `s`. The first states
  that each grade of the support filtration of normalized induction
  restricted to `Q` is naturally the orbit piece
  `Langlands.Geometric.orbitPiece P Q (s.representative i)` of the inducing
  representation. The second identifies each Jacquet support grade with the
  normalized `V`-coinvariants of that orbit piece, when `V ∩ Q` is a limit of
  compact subgroups. `inductionSupportOrbitIso` is the only direct user of
  the Mackey filtration in the closure.
- The Mackey filtration. `Langlands.Geometric.closedSubgroupMackeyFiltration`
  (module `Geometric.ClosedSubgroupMackeyProof`,
  [page](../../Geometric/ClosedSubgroupMackeyProof.md)) proves
  `ClosedSubgroupMackeyFiltration` (module `Geometric.ClosedSubgroupStatement`).
  This is Bernstein–Zelevinsky 1977, 5.2, with trivial localization
  subgroups and characters. Let `G` be a nonarchimedean, locally compact,
  Hausdorff, σ-compact topological group with closed subgroups `P` and `Q`.
  Let `s : OrderedDoubleCosets P Q n` be any supplied finite ordering of the
  `Q`-orbits of the cosets `P w⁻¹` in `P \ G`: they cover `P \ G`, are
  pairwise disjoint and have open initial unions. Then the support
  filtration of compact induction from `P`, restricted to `Q`, has the
  functors `orbitPiece P Q w` as its natural graded pieces, for all smooth
  complex representations of `P`. The functor `orbitPiece P Q w` pulls a
  representation of `P` back along `q ↦ w⁻¹ q w` from `Q ∩ w P w⁻¹` and
  then compactly induces it to `Q`.
  The proof applies `OrderedDoubleCosets.supportGradedOrbitIsoOfExtension`
  with `closedOrbitSectionExtension` and `cosetOrbitHomeomorph`.
- Section extension. `Langlands.Geometric.closedOrbitSectionExtension`
  (module `Geometric.OrbitSectionExtensionProof`) proves
  `ClosedOrbitSectionExtension` (module
  `Geometric.OrbitSectionExtensionStatement`). Take the same topological
  setting, closed `P` and `Q`, `w ∈ G`, and an open subset `U` of `P \ G`
  that contains the `Q`-orbit of `P w⁻¹` as a relatively closed subset. Then
  every compactly induced section `g` on that orbit extends, for every
  smooth complex representation of `P`. The section `g` is a compactly
  induced function on `Q` for the stabilizer `Q ∩ w P w⁻¹` and the
  conjugated representation. The extension is a compactly induced function
  `f` from `P`, supported over `U`, with `f(w⁻¹ q) = g(q)` for all
  `q ∈ Q`. Its direct users in the closure are
  `closedSubgroupMackeyFiltration` and
  `OpenOrbitSupportPair.restriction_surjective` (next subsection). It lies
  in all five closures.

The functor `geometricTermFunctor` (module `GeometricK0Target`) is reached
as the definition of these grades. The rational geometric `K_0` expansion
`rationalGeometricK0Expansion` is not reached. The closure of the assembly
contains none of `exists_pointInducedJacquetGeometricFiltration`,
`pointInducedJacquetGeometricFiltration_of_leviWeyl`,
`pointGeometricObjectFiltrationOfEpsilonBalance`,
`pointMinimalOrbitOrderingIdentityLast`, `jacquetSupportFiltration`,
`jacquetSupportGeometricTermIso`, `geometricEpsilon_mul_eq_one`,
`inductionSupportOrbitIso`, `jacquetSupportOrbitIso`,
`closedSubgroupMackeyFiltration` and
`OrderedDoubleCosets.supportGradedOrbitIsoOfExtension`. It contains
`closedOrbitSectionExtension`, through the route below.

#### The corrected-transition route

The assembly reaches the single-cell calculation of the same analysis, not
a full geometric lemma. `rationalSharpClassFormula_of_association` calls
`rationalSharpClassFormula_of_open`. That theorem applies the published
`rationalCorrectedGradedTransitionStatement` (module
`RationalCorrectedGradedTransitionProof`). The search found the chain
`rationalSharpClassFormula_of_open`,
`rationalCorrectedGradedTransitionStatement`,
`rationalCorrectedGradedTransitionStatement_of_inputs`,
`CorrectedFiltration.correctedGradedTransitionTarget_of_orbitData`,
`CorrectedFiltration.stepGradedMap`, `CorrectedFiltration.stepRestriction`,
`CorrectedFiltration.orbitRestriction`,
`Langlands.Geometric.OpenOrbitSupportPair.smoothQuotientIso`,
`OpenOrbitSupportPair.quotientIso`,
`OpenOrbitSupportPair.restriction_surjective`,
`Langlands.Geometric.closedOrbitSectionExtension`. This is the chain of the
restriction `R_s`. For the comparison `Θ_s` the search found the chain
`rationalCorrectedGradedTransitionStatement_of_inputs`,
`CorrectedFiltration.nonempty_orbitJacquetData_of_isLimitOfCompactSubgroups`,
`CorrectedFiltration.nonempty_orbitJacquetData`,
`CorrectedFiltration.orbitJacquetData`,
`CorrectedFiltration.orbitJacquetMap`,
`Langlands.Induction.splitKernelValueIntegral`. The names
`CorrectedFiltration.…` are in `Langlands.Aubert.General`. The closures
containing `stepRestriction`, `orbitRestriction` and the declarations of
`OpenOrbitSupportPair` are those of the assembly and of
`rationalCorrectedGradedVanishing`. The following lie in the closure of the
assembly and in none of the four input closures. They are
`OrbitJacquetData`, `nonempty_orbitJacquetData_of_isLimitOfCompactSubgroups`,
`nonempty_orbitJacquetData` and `orbitJacquetData`. They also include
`orbitJacquetMap` with its lemmas `orbitJacquetMap_unipotent`,
`orbitJacquetMap_levi`, `orbitJacquetMap_surjective`,
`orbitJacquetMap_ker_le` and `orbitJacquetMap_transition`, and
`orbitTransition_invariant` and `orbitTransition_descent_injective`.
Finally they include `splitKernelValueIntegral`, `stepGradedMap` with
`stepGradedMap_mk`, `stepGradedMap_surjective`, `stepGradedMap_eq_zero_iff`
and `stepGradedMap_transition`, and the two rational dischargers named at
the end of this subsection.

- `Langlands.Geometric.OpenOrbitSupportPair P Q w` (module
  `Geometric.OpenSupportOrbitQuotient`) is a pair of subsets
  `lower ⊆ upper` of `P \ G`, both open and invariant under the right
  action of `Q`. Their difference `upper \ lower` is the single `Q`-orbit
  `cosetOrbit P Q w` of `P w⁻¹`.
- Restriction to the orbit (same module). Here `G` is a locally compact
  σ-compact topological group with closed `P` and `Q`.
  `OpenOrbitSupportPair.restriction` is the natural map sending a
  compactly induced function supported over `upper` to
  `q ↦ f(w⁻¹ q)` in `orbitPiece P Q w`. Its kernel consists of the functions
  supported over `lower`: this is `restriction_zero_iff_lower`, for any
  representation over any commutative ring, and `restriction_kernel`.
  `restriction_surjective` adds that `G` is nonarchimedean and Hausdorff.
  It gives surjectivity for smooth complex representations, by
  `closedOrbitSectionExtension`. `quotientIso` combines these: the
  quotient of the compactly induced functions supported over `upper` by
  those supported over `lower` is naturally isomorphic to
  `orbitPiece P Q w`.
- The compact-to-smooth comparison. `OpenOrbitSupportPair.compactSmoothQuotientIso`
  and `OpenOrbitSupportPair.smoothQuotientIso` (module
  `Aubert.CorrectedSupportOrbitQuotient`) assume that `G` is locally
  compact, σ-compact, nonarchimedean and Hausdorff, that `P` and `Q` are
  closed, and that `P \ G` is compact. The first identifies the
  compact-support and smooth-support quotients of the pair, through
  `Langlands.Geometric.rawSupportCompactSmoothIso`. The second identifies
  the smooth-support quotient, as a functor on smooth complex
  representations of `P`, naturally with `orbitPiece P Q w`.
  `smoothQuotientIso_hom_projection_eval` states that it evaluates as
  `q ↦ f(w⁻¹ q)`.
- `CorrectedFiltration.orbitRestriction` (module `CorrectedGradedReduction`)
  is the support quotient projection followed by `smoothQuotientIso`. It
  applies to an open orbit support pair of closed subgroups `Q₁` and `Q₂`
  with compact `Q₁ \ G`. `orbitRestriction_eval`,
  `orbitRestriction_eq_zero_iff` and `orbitRestriction_surjective` give its
  values, its kernel and its surjectivity.
- `CorrectedFiltration.SurvivingSupportHypotheses.supportPair` (same module)
  is an open orbit support pair on `P_J \ G`, `J = S \ s`. It is formed by
  the images of the modified support sets `G_{θ_i'}` and `G_{θ_{i+1}'}`,
  and its new orbit is `P_J m⁻¹ P_I`. The hypotheses
  `SurvivingSupportHypotheses` (module `CorrectedGradedInterface`) state
  that both support sets are open and the larger one is left
  `P_J`-invariant. They also state that the difference of the two sets is
  the double coset `P_J m⁻¹ P_I`.
- `CorrectedFiltration.stepRestriction` (same module) is the restriction
  `R_s` of the functions of `E_J` supported in `G_{θ_{i+1}'}` to the cell
  `P_J m⁻¹ P_I`. It lands in `orbitPiece P_J P_I m` of the inducing
  object, and `R_s f (q) = f(m⁻¹ q)` (`stepRestriction_eval`).
  `stepRestriction_eq_zero_iff` identifies its kernel with the step `i`,
  the functions supported in `G_{θ_i'}`. `stepRestriction_surjective`
  states that it is surjective. The scope has the following parts. The
  families `P`, `M` and `U` are indexed by the finite subsets of a finite
  linearly ordered set `ι` (the simple roots in the rational instance), with
  semidirect decompositions, closed `U_J` and unimodular modulus
  (`IsUnimodularModulus`). A subgroup `T` is given whose relative Weyl group
  `W(T)` is finite with decidable equality (`Fintype` and `DecidableEq`
  instances on `Group.RelativeWeyl.Weyl T`). The step filtration lists the
  elements of `W(T)` in order of length, which uses this finiteness. A
  finite set of Coxeter generators alone would allow an infinite Coxeter
  group. There is a Coxeter system `cs` of `W(T)` with generators indexed
  by `ι`. `G` is locally compact, σ-compact, nonarchimedean and Hausdorff,
  each `P_J` is closed and each `P_J \ G` is compact. The surviving support
  hypotheses hold at `(I, s, i, m)`. The object `E` is any smooth
  representation, with no finite length or admissibility condition.
  `stepRestriction` itself uses no monotonicity of `P` or `U`.
- The orbit Jacquet data. `CorrectedFiltration.OrbitJacquetData` (module
  `CorrectedGradedInterface`) is indexed by `I`, a smooth representation
  `E` of `G`, a Weyl element `w`, an element `m` of `G` and an index set `K`
  with `hK : x ∈ M_I ↔ m⁻¹ x m ∈ M_K`, that is `m⁻¹ M_I m = M_K`. Its
  parameters are a locally compact nonarchimedean group `G`, families
  `P`, `M` and `U` with semidirect decompositions and closed `U_J`, an
  antitone `U` (`hU : Antitone U`, used by the transition field) and a
  Coxeter system of `W(T)`. It does not assume that `W(T)` is finite. For every
  surviving `J = S \ s`, meaning `K ⊆ J` and `w` minimal in `W_J w W_I`, it
  gives a linear map `Θ_s` from the orbit piece
  `orbitPiece P_J P_I m` of the inducing object to
  `Ad(m)(r_K E) = (conjugationFunctor m hK).obj (r_K E)`. The inducing
  object is the coinvariant space `E_{U_J}` with `P_J` acting by
  `p · [v] = [p v]`, so the orbit piece is
  `c-Ind_{P_I ∩ m P_J m⁻¹}^{P_I}(E_{U_J} ∘ Ad(m⁻¹))`. The fields state the
  following. `Θ_s` is `U_I`-invariant. It is `M_I`-equivariant for the
  normalized action: `δ_{U_I}(l)^{-1/2} Θ_s(l · φ) = l · Θ_s(φ)`, where `l`
  acts on `Ad(m)(r_K E)` through `m⁻¹ l m ∈ M_K`. It is surjective, and its
  kernel lies in the actual `U_I`-relations (the span of the
  `u · φ - φ`). Functions related by the pointwise transition
  `E_{U_J} → E_{U_{J'}}`, for surviving `s ⊆ t` and `J' = S \ t`, have the
  same image.
- The map. `CorrectedFiltration.orbitJacquetMap` (module
  `CorrectedOrbitJacquet`) is
  `Θ φ = ∫_{(U_I ∩ m U_K m⁻¹) \ U_I} [φ(n)]_{U_K} dν`. Here `[·]_{U_K}` is
  the transition `E_{U_J} → E_{U_K}`, defined because `U_J ≤ U_K`, and `ν`
  is a quotient measure. The map is `Langlands.Induction.splitKernelValueIntegral`
  (module `Induction.SplitKernelValueIntegral`) for the Levi projection
  `P_I →* M_I`, the orbit stabilizer `P_I ∩ m P_J m⁻¹` and the kernel
  intersection `{n ∈ U_I : m⁻¹ n m ∈ U_K}`. It assumes the first radical
  hypothesis (S1), `m⁻¹ x m ∈ P_J ⇒ m⁻¹ x m ∈ U_K` for `x ∈ U_I`. By
  `orbitKernelIntersection_iff` the kernel intersection is then
  `U_I ∩ m P_J m⁻¹`, and by `orbitTransition_invariant` the transition
  kills the action of this group, so the integrand is defined on the
  quotient. The full list of its hypotheses is as follows. `G` is a
  nonarchimedean topological group (`TopologicalSpace G` and
  `NonarchimedeanGroup G`). The map does not assume that `G` is locally
  compact: the section variable `LocallyCompactSpace G` is not among its
  parameters. `P_I = M_I ⋉ U_I` is a semidirect decomposition. `P_J` normalizes `U_J`
  (`P_J ≤ normalizer U_J`), so that `P_J` acts on `E_{U_J}`. Further
  `U_J ≤ U_K` and `U_K ≤ P_J`, and (S1) holds. The Levi condition
  `m⁻¹ x m ∈ P_J` holds for `x ∈ M_I`, and the Levi projection
  `P_I → M_I` is continuous. The quotient `(U_I ∩ m U_K m⁻¹) \ U_I` carries
  a measurable structure that is its Borel structure (`BorelSpace`), and
  `ν` is a measure on it that is finite on compact sets
  (`IsFiniteMeasureOnCompacts`). `E` is any smooth complex representation,
  with no finite length or admissibility condition.
- Its properties (same module) have the following hypotheses, in addition
  to those of the map.
  - `orbitJacquetMap_unipotent` gives `U_I`-invariance. It needs only that
    right translation by every element of the kernel of the Levi
    projection (that is, of `U_I`) preserves `ν`. It does not use the local
    compactness of `G`.
  - `orbitJacquetMap_transition` gives transition compatibility. For a
    second index `J'` with `P_{J'}` normalizing `U_{J'}`,
    `U_J ≤ U_{J'} ≤ U_K`, `U_K ≤ P_{J'}`, (S1) and the Levi condition for
    `P_{J'}`, functions related by the pointwise transition
    `E_{U_J} → E_{U_{J'}}` have the same image. The reason is that the
    coinvariant transitions compose: `E_{U_J} → E_{U_{J'}} → E_{U_K}` is
    `E_{U_J} → E_{U_K}`. It does not use the local compactness of `G`.
  - `orbitJacquetMap_surjective` gives surjectivity. It assumes that `G`
    is locally compact (`LocallyCompactSpace G`) and Hausdorff, and that
    `P_I`, `U_I` and `P_J` are closed. The proof uses these to make the
    closed subgroups `P_I` and `U_I` (the kernel of the Levi projection)
    locally compact. It assumes
    Borel structures on the kernel `U_I` of the Levi projection and on the
    kernel intersection, Haar measures `μN` on the first and `μI` on the
    second that are regular and right invariant, and that `ν` is
    compatible with them (`IsCompatible`). The proof uses the surjectivity
    of the transition `E_{U_J} → E_{U_K}` and a basis of compact open
    subgroups of `U_I` (`splitKernelValueIntegral_surjective`).
  - `orbitJacquetMap_ker_le` has the hypotheses of the surjectivity,
    including the local compactness of `G`, the
    second radical hypothesis (S2), `m x m⁻¹ ∈ U_I` for `x ∈ M_J ∩ U_K`,
    and a semidirect decomposition `P_J = M_J ⋉ U_J`. Under (S2) the
    transition descends to an injective map
    `(E_{U_J})_{U_I ∩ m U_K m⁻¹} → E_{U_K}`
    (`orbitTransition_descent_injective`). Hence `Θ φ = 0` puts `φ` in the
    actual `U_I`-relations.
  - `orbitJacquetMap_levi` gives the normalized `M_I`-equivariance. It
    assumes that `G` is locally compact and Hausdorff and that `P_I`,
    `U_I`, `U_K` and `P_J` are closed. The proof uses these to make `P_I`,
    the kernel `U_I` and the kernel intersection locally compact. It assumes a semidirect decomposition `P_K = M_K ⋉ U_K`,
    `hK`, and the squared modulus identity
    `δ_{U_I}(l) δ_{U_K}(m⁻¹ l m) = δ_{U_I ∩ m U_K m⁻¹}(l)²` for `l ∈ M_I`.
    It also assumes the Borel structures above, a regular Haar measure `μN`
    on `U_I` (right invariance is not required), a regular right-invariant
    Haar measure `μI` on the kernel intersection, and the compatibility of
    `ν` with them. The proof uses the section law, and the scalar step is
    `inv_sqrt_mul_ratio_eq`.
- Existence of the data. `CorrectedFiltration.orbitJacquetData` (same
  module) assembles these maps into `OrbitJacquetData`. Here `G` is a
  locally compact, Hausdorff, nonarchimedean group, `P` is a monotone
  family of closed subgroups and `U` an antitone family of closed
  subgroups, with semidirect decompositions `P_J = M_J ⋉ U_J`. The
  decomposition gives that `P_J` normalizes `U_J`. It assumes (S1) and (S2)
  at every surviving `s`, the continuity of the Levi projection of `P_I`
  and the squared modulus identity. It takes Borel structures on `U_I`, on
  the kernel intersection and on the quotient `(U_I ∩ m U_K m⁻¹) \ U_I`.
  It also takes regular right-invariant Haar measures on the first two and
  a measure `ν` on the quotient that is finite on compact sets and
  compatible with them. `K ⊆ J` gives `U_J ≤ U_K` and `U_K ≤ P_K ≤ P_J`.
  Together with `hK` it gives `m⁻¹ M_I m = M_K ⊆ P_J`. The structure
  `OrbitJacquetData` and the constructions of this item take a Coxeter
  system of `W(T)`, but they do not assume that `W(T)` is finite.
  `nonempty_orbitJacquetData` replaces the measures by the hypothesis that
  every element of `U_I` lies in a compact open subgroup. Under it the Haar
  measures of `U_I` and of `U_I ∩ m U_K m⁻¹` are right invariant
  (`Langlands.Haar.compactOpenCoverUnimodularity`), and a compatible
  quotient measure exists (`Langlands.QuotientIntegration.compatibleMeasureExists`).
  `nonempty_orbitJacquetData_of_isLimitOfCompactSubgroups` replaces that
  hypothesis by the compact-limit hypothesis: `U_I`, as a subgroup of
  `P_I`, is a limit of compact subgroups. The element hypothesis then
  follows from `exists_compactOpen_mem_of_isLimitOfCompactSubgroups`. Its
  full scope is the following. `G` is a locally compact, Hausdorff,
  nonarchimedean group. `P`, `M` and `U` are families indexed by the finite
  subsets of a finite linearly ordered set, with semidirect decompositions
  `P_J = M_J ⋉ U_J`, closed `U_J` and `P_J`, `P` monotone and `U` antitone.
  It also takes a Coxeter system of the relative Weyl group `W(T)` of a
  subgroup `T`, and any `I`, `E`, `w ∈ W(T)`, `m ∈ G` and `K` with `hK`.
  It assumes (S1) and (S2) at every surviving `s`, the continuity of the
  Levi projection of `P_I`, the squared modulus identity and the
  compact-limit hypothesis. `E` has no finite length or admissibility
  condition.
- The graded maps. `CorrectedFiltration.stepGradedMap` (module
  `CorrectedGradedReduction`) is `β_s [f] = Θ_s (R_s f)` on the step `i + 1`
  of `r_I(E_J)` (`stepGradedMap_mk`). It is built by the general descent
  `gradedMap`, using the `U_I`-invariance and normalized
  `M_I`-equivariance of `Θ_s`. Besides the hypotheses of `stepRestriction`
  at `(I, s, i, m)`, including the finite relative Weyl group, it assumes
  the compact-limit hypothesis on `U_I` and that `U` is antitone
  (`hU : Antitone U`). It also takes an index set `K` with `hK`, orbit
  Jacquet data at `(I, E, w, m, K)`, `K ⊆ J` and the minimality of `w` in
  `W_J w W_I`. `stepGradedMap_surjective` follows from the surjectivity of
  `R_s` and of `Θ_s` (`gradedMap_surjective`).
  `stepGradedMap_eq_zero_iff` states that the kernel of `β_s` is the step
  `i`. It follows from `gradedMap_eq_zero_iff`: the kernel is the image of
  `ker R_s`, which is the step `i`, because `R_s` is surjective and
  `ker Θ_s` lies in the `U_I`-relations. `stepGradedMap_transition`
  states that, for surviving `s ⊆ t`, `β_t ∘ r_I(φ^J_{J'}) = β_s` on the
  step `i + 1`. It follows from the transition field of the data. It
  assumes in addition that `P` is monotone (`hP : Monotone P`), because
  the transition `φ^J_{J'} : E_J → E_{J'}` of the complex, for
  `J' = S \ t ⊆ J`, is built from `P_{J'} ≤ P_J` and `U_J ≤ U_{J'}`. It
  also assumes the surviving support
  hypotheses at `(I, t, i, m)`, `K ⊆ S \ t` and the minimality of `w` in
  `W_{S \ t} w W_I`.
  `correctedGradedTransitionTarget_of_orbitData` assembles these into
  `CorrectedGradedTransitionTarget`. For `E` in the support category,
  every grade `i` with length-ordered Weyl element `w`, every lift `m` of
  `w⁻¹` to the normalizer of `T`, every `K` with `hK` and every surviving
  `s` (`K ⊆ J` and `w` minimal in `W_J w W_I`), the target gives a
  surjective intertwiner from the step `i + 1` of `r_I(E_J)` onto
  `Ad(m)(r_K E)`. Its kernel is the step `i`, and it is compatible with
  the transitions. Its scope is the following. It has the hypotheses of
  `stepRestriction` listed above, including the finite relative Weyl
  group with decidable equality and the Coxeter system `cs`. `P` is
  monotone and `U` is antitone (`hP : Monotone P`, `hU : Antitone U`). The
  target statement itself takes these two premises, since it states the
  compatibility with the transitions of the complex. It adds closed Levi
  subgroups `M_I`, the parabolic decompositions inside each `M_I` and the
  association relation that define the support category. It assumes three
  families of data.
  - `hsupp`: the surviving support hypotheses
    `SurvivingSupportHypotheses P T cs I s i m` for every `I`, every `s`,
    every grade `i` and every lift `m` of `w_i⁻¹`, whenever `w_i` is
    minimal in `W_{S \ s} w_i W_I`. This premise does not involve `K`. It
    is required at every such minimal cell. The condition `K ⊆ J` enters
    only afterwards, in the comparison maps `Θ_s` and `β_s`, which are
    formed for surviving `s` only.
  - `hNc`: for every `I`, the group `U_I`, as a subgroup of `P_I`, is a
    limit of compact subgroups.
  - `hD`: orbit Jacquet data for every `I`, every `E` in the support
    category, every grade `i`, every lift `m` of `w_i⁻¹` and every `K`
    with `hK`.

  Thus `Θ_s ∘ R_s` identifies the quotient of the step `i + 1` of
  `r_I(E_J)` by the step `i` with `Ad(m)(r_K E)`, compatibly in `s`.

In the rational instance, `rationalCorrectedGradedTransitionStatement_of_inputs`
(module `RationalCorrectedGradedReduction`) gets the closed standard
parabolics from `isClosed_standard_parabolic` and the σ-compactness of the
rational points from `reductiveRationalPoint_secondCountable`. The theorem
`rationalCorrectedGradedTransitionInputs_of_points_of_squaredModulus` (module
`RationalCorrectedGradedTransitionProof`) supplies two further inputs. The
compactness of `P_J \ G` comes from `compactSpace_leftQuotient_parabolic`
and `BruhatTits.dynamicParabolicQuotientCompact`. The surviving support
hypotheses come from
`rationalCorrectedSurvivingSupportStatement_of_prerequisites` (module
`RationalCorrectedSupportAssembly`). The pairs are thus the actual
consecutive pairs of modified supports of the standard parabolics of the
rational points.

The same two theorems supply the orbit Jacquet comparison.
`rationalCorrectedGradedTransitionStatement_of_inputs` applies
`nonempty_orbitJacquetData_of_isLimitOfCompactSubgroups` to the standard
families at every grade `n` and every lift `m` of `w⁻¹`, where `w` is the
`n`-th length-ordered Weyl element, and every `K` with `L_K = m⁻¹ L_I m`.
Here `L_I = levi i ν I` plays the role of `M_I` above, and `P_I` and `U_I`
are `parabolic i ν I` and `unipotent i ν I`. The semidirect decompositions
are `isSemidirectDecomposition_of_standardCocharacterStatement`. The
continuity of the Levi projection comes from
`continuous_standard_projection`. The compact-limit hypothesis comes from
`isLimitOfCompactSubgroups_subgroupOf` and the premise that each standard
unipotent radical is a limit of compact subgroups. Monotonicity and
antitonicity come from `standardParabolic_monotone` and
`standardUnipotent_antitone`. The radical and modulus hypotheses come from
two rational dischargers, through
`rationalCorrectedGradedTransitionInputs_of_points_of_squaredModulus`.

- `rationalCorrectedOrbitRadicalIntersectionStatement` (module
  `RationalCorrectedOrbitRadicalProof`) proves
  `RationalCorrectedOrbitRadicalIntersectionStatement` (module
  `RationalCorrectedOrbitRadicalTarget`). It gives (S1) and (S2), that is
  `m⁻¹ U_I m ∩ P_J ⊆ U_K` and `m (L_J ∩ U_K) m⁻¹ ⊆ U_I`, for every
  surviving `J = S \ s`.
- `rationalCorrectedOrbitSquaredModulus` (module
  `RationalCorrectedOrbitModulusProof`) proves
  `RationalCorrectedOrbitSquaredModulusStatement` (module
  `RationalCorrectedOrbitModulusTarget`). It gives the identity
  `δ_{U_I}(l) δ_{U_K}(m⁻¹ l m) = δ_{U_I ∩ m U_K m⁻¹}(l)²` for all
  `l ∈ L_I`.

Both statements quantify over the structural premises of
`RationalCorrectedGradedTransitionStatement`. These are a nonarchimedean
local field `k` and a connected reductive `G` with a maximal split torus.
The point topology is locally compact, Hausdorff and nonarchimedean, and
the cocharacter is generic. `StandardCocharacterStatement`,
`StandardParabolicOrderStatement` and `StandardLeviIntersectionStatement`
hold. A relative root system and the point normalizer and centralizer
comparisons are given. The standard unipotent radicals and Levi subgroups
are closed, and the unipotent radicals are limits of compact subgroups.
They also take a linear order on the simple roots, a finite Weyl group and
a supplied actual Coxeter system, with the root-length and positive
simple-reflection comparisons and the standard-Levi Weyl identification.
Both are proved for every grade `n`, every lift `m` of `w⁻¹` and every `K`
with `L_K = m⁻¹ L_I m`. Neither involves a representation.

### Adjointness

Only first adjointness (Frobenius reciprocity for normalized induction) is
used. `Langlands.Aubert.General.FirstAdjointness.equiv` (module
`FirstAdjointness`, [page](FirstAdjointness.md)) is the linear equivalence
between intertwiners `A → i(σ)` and intertwiners `r(A) → σ` for the actual
normalized functors of a semidirect decomposition with closed radical `U`
satisfying `IsUnimodularModulus`, in a locally compact nonarchimedean group,
with independent group and carrier universes; it assumes neither finite
length nor admissibility. It is built from
`Langlands.Jacquet.CharacterReciprocity.evaluation`, `evaluation_translate`
and `evaluation_covariance`. It is in all five closures. Its direct users in
the closure are `CuspidalEmbedding.adjointOfJacquetMap`,
`CuspidalEmbedding.adjointOfJacquetMap_injective`,
`JacquetCommonConstituent.of_nontrivial_jacquet`,
`exists_common_irreducible_of_jacquet_map`,
`hom_eq_zero_of_isCuspidalFor_of_induction`,
`no_cuspidal_subquotient_of_induction_splitting` and
`supportCategoryInductionJacquet_of_decomposition_and_splitting`, all in the
namespace `Langlands.Aubert.General`.

The assembly itself reaches it through support Jacquet vanishing (step 1
above): the search found the chain
`rationalSupportCategoryJacquetVanishing_of_dynamicCompact_and_association`,
`dynamicAssociatedSubsetOfNonzeroJacquet`,
`rationalAssociatedSubsetOfNonzeroJacquet`,
`associatedSubsetOfNonzeroJacquet`,
`JacquetCommonConstituent.of_nontrivial_jacquet`, and, for
`CuspidalEmbedding.adjointOfJacquetMap`, the chain through
`exists_induced_cuspidal_presentation_of_leviCompact`,
`exists_cuspidal_embedding_in_levi` and
`CuspidalEmbedding.exists_irreducible_quotient_embedding`. From the input
`rationalSupportCategoryInductionJacquet` it is reached through
`supportCategoryInductionJacquet_of_decomposition_and_splitting`.

No second adjointness is reached: no constant of a `Langlands` module whose
name contains `SecondAdjoint` or `secondAdjoint`, and in particular neither
`normalizedSecondAdjointness` nor `leviSecondAdjointness_of_structure`. The
Levi Frobenius reciprocities `leviFrobeniusReciprocity` and
`leviUnnormalizedFrobeniusReciprocity` are not reached. The other reached
constants of `Langlands` modules with "adjoint", "Frobenius" or "reciprocity"
in their names belong to algebraic groups, buildings, integral models, class
field theory and linear algebra: adjoint groups and root data, adjoint
actions, and Frobenius morphisms or elements.

## Sources

The target is Anne-Marie Aubert, « Dualité dans le groupe de Grothendieck de
la catégorie des représentations lisses de longueur finie d'un groupe
réductif p-adique », Trans. Amer. Math. Soc. 347 (1995), Corollaire 3.9 (a),
printed p. 2189 (`aubert-1995-duality`), extended from the cuspidal series
`𝔈(I)` to finite-length members of `Alg({I})` as in the erratum, Trans. Amer.
Math. Soc. 348 (1996), printed p. 4690 (`aubert-1996-duality-erratum`). The
original proof rests on Théorème 3.6, used here in its corrected form. The
inputs formalize Aubert's erratum, pp. 4687–4689, with the double-coset
correction of D. Ban and C. Jantzen (`ban-jantzen-2016-duality`), and David
Renard, *Représentations des groupes réductifs p-adiques* (French edition
dated 9 July 2026, `renard-2026-representations-groupes-reductifs-padiques`),
VI.5.4 and VI.7.2–VI.7.3. This module adds no translation of the literature;
the statement's page records the source correspondence.
