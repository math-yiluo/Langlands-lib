# Corrected Theorem 3.6 for the canonical actual complex

Module `Langlands.Representation.Aubert.General.CanonicalRationalCorrectedTheorem36Proof`,
namespace `Langlands.Aubert.General.RationalPointFamily`.

The theorem `canonicalRationalCorrectedTheorem36` proves exactly the published
proposition `CanonicalRationalCorrectedTheorem36Statement.{u, v}`
(module `CanonicalRationalComplexTargets`, [statement](CanonicalRationalComplexTargets.md)).
It has no hypotheses.

```
theorem canonicalRationalCorrectedTheorem36 :
    CanonicalRationalCorrectedTheorem36Statement.{u, v}
```

The field universe `u` and the carrier parameter `v` are independent universe
parameters of the theorem. The proof uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

## What is proved

Let `k : Type u` be any nonarchimedean local field, of characteristic zero or
positive characteristic. Let `G` be a connected reductive group scheme over
`Spec k` (`hG`), `i : T → G` a maximal split torus (`hi`) and `ν` a generic
cocharacter (`hν`). Give `G(k) = RationalPoint k G.X` the canonical point
topology `pointTopology`, with the affineness, smoothness, local compactness,
nonarchimedean and Hausdorff instances that the statement installs from published
theorems. Take the finite enumeration `simpleRelativeRootFintype` of the simple
relative roots `SimpleRoot i ν` built from `relativeRootSystem`, and any linear
order on `SimpleRoot i ν`. The subgroup families are the canonical standard
families `parabolic i ν`, `levi i ν` and `unipotent i ν`. The structural proofs
are fixed by the statement:

- the semidirect decompositions
  `isSemidirectDecomposition_of_standardCocharacterStatement` at
  `standardCocharacter`;
- closedness of the radicals `canonicalStandardUnipotent_isClosed`, and their
  unimodularity `standardUnipotent_isUnimodular` from the compact-limit
  property;
- monotonicity `standardParabolic_monotone` and `standardUnipotent_antitone`
  at `standardParabolicOrder`;
- the endpoints `standardParabolic_univ` and `standardUnipotent_univ` at
  `standardParabolicEndpoints`;
- the root association `rootAssociation i ν` at the canonical comparisons
  `canonicalPointNormalizerComparison` and
  `canonicalPointCentralizerComparison`;
- closedness of the Levi `canonicalStandardLevi_isClosed`, and the
  inside-Levi decompositions `isSemidirectDecomposition_in_levi` at
  `standardLeviIntersection`.

For every standard subset `I` of the simple roots, the theorem gives
`CorrectedTheorem36Statement.{u, u, max (u + 1) v}` at these data
([generic target](CorrectedTheorem36.md)). That is: every smooth complex
representation `E` of `G(k)` with carrier in `Type (max (u + 1) v)` that lies
in the actual support category `Alg({I})` (`IsInSupportCategory … I … E`) has
an actual normalized complex that is exact strictly before its retained
terminal term (`StandardComplex.IsExactBeforeTerminal … E I`). So in every
removed-root degree `k < |S| - |I|`, the kernel of the actual differential
equals the image of the preceding one.

No hypothesis restricts this scope. The group may be nonsplit or
non-quasi-split, and groups of relative rank zero are included. The subset `I`
may be empty, and the type `SimpleRoot i ν` may itself be empty. The
representation `E` needs no finite-length, irreducibility or admissibility
assumption. The terminal cokernel in degree `|S| - |I|` is retained; the
theorem does not assert that it vanishes.

## The Lean proof

The proof is the term

```
canonicalRationalCorrectedTheorem36Reduction.{u, v}
  CuspidalSupport.rationalWholeCuspidalCategoryDecomposition.{u, max (u + 1) v}
  rationalCorrectedGradedVanishing.{u, v}
```

It uses three published theorems.

1. **The reduction.** `canonicalRationalCorrectedTheorem36Reduction`
   (module `CanonicalRationalCorrectedTheorem36ReductionProof`) proves
   `CanonicalRationalCorrectedTheorem36ReductionStatement.{u, v}`
   (module `CanonicalRationalComplexReductionStatements`), the curried implication

   ```
   CuspidalSupport.RationalWholeCuspidalCategoryDecompositionStatement.{u, max (u + 1) v} →
     RationalCorrectedGradedVanishingStatement.{u, v} →
       CanonicalRationalCorrectedTheorem36Statement.{u, v}
   ```

   From the whole-category decomposition it derives cuspidal Jacquet-factor
   extraction, support association, induction-Jacquet stability of the
   support categories and exactness detection on them. With the published
   rational Bruhat decomposition `GroupScheme.rationalBruhat` and the graded
   transition theorem `rationalCorrectedGradedTransitionStatement`, the last
   two of these and the graded vanishing input are the five fields of the
   structure `RationalCorrectedExactnessInputs` to which it applies
   `rationalCorrectedTheorem36_of_inputs` (module
   `RationalCorrectedExactnessReduction`). The result is the non-canonical
   corrected Theorem 3.6, `RationalCorrectedTheorem36Statement`, which the
   reduction specializes to the canonical structural data listed above.
   [Reduction](CanonicalRationalCorrectedTheorem36ReductionProof.md)
2. **Renard VI.3.5.** `CuspidalSupport.rationalWholeCuspidalCategoryDecomposition`
   (module `CuspidalSupport.RationalWholeCuspidalDecompositionProof`) is a
   closed proof of the proposition
   `RationalWholeCuspidalCategoryDecompositionStatement.{uF, uV}`: the theorem
   takes no arguments, while the proposition quantifies over its own
   premises. For every nonarchimedean local field `F`, connected reductive
   `G`, maximal split torus `i` and generic cocharacter `ν`, with `G(F)`
   carrying `rationalPointTopology F G.X`, it assumes local compactness, the
   nonarchimedean-group property and Hausdorffness of `G(F)` (instance
   arguments), the standard-cocharacter statement
   `hStandard : StandardCocharacterStatement`, a relative root system
   `hRoots : HasRelativeRootSystem i`, and closedness `hU` of every standard
   unipotent point subgroup. Under these premises the whole category of
   smooth complex representations of `G(F)` splits into the factor whose
   actual subquotients are all cuspidal and the factor with no nonzero
   cuspidal actual subquotient, cuspidality being taken for the semidirect
   family `isSemidirectDecomposition_of_standardCocharacterStatement` built
   from `hStandard` and the simple-root enumeration built from `hRoots`. It is
   used at `uF := u` and `uV := max (u + 1) v`.
   [Statement](../../CuspidalSupport/RationalWholeCuspidalDecompositionStatement.md)
   [Proof](../../CuspidalSupport/RationalWholeCuspidalDecompositionProof.md)
3. **Corrected graded vanishing.** `rationalCorrectedGradedVanishing`
   (module `RationalCorrectedGradedVanishingProof`) is a closed proof of the
   proposition `RationalCorrectedGradedVanishingStatement.{u, v}`, which also
   quantifies over its own premises. With `G(k) = RationalPoint k G.X` under
   `pointTopology`, these are: the local compactness, nonarchimedean and
   Hausdorff instances of `G(k)`; the structural data `hStandard`,
   `hInter : StandardLeviIntersectionStatement`, `hRoots`, the point
   normalizer and centralizer comparisons `hN` and `hZ`, and closedness `hU`
   of the standard unipotent subgroups and `hM` of the standard Levis; a
   linear order on `SimpleRoot i ν` and `[Fintype (Weyl i)]`; and actual
   Coxeter data, namely a Coxeter matrix `CM` and a system
   `cs : ActualCoxeterSystem (torusPoints i) CM` satisfying
   `RootLengthComparison i ν hN hZ cs`,
   `PositiveSimpleReflectionComparison i ν hN hZ cs` and
   `actualLeviWeylIdentification (torusPoints i) (levi i ν) cs`. The length
   order on the Weyl group in the conclusion is that of `cs`. Under these
   premises, for every smooth `E` in `Alg({I})`, a nonzero change of the
   actual support filtration of `r_I(E_J)` at the length-ordered Weyl
   element `w` forces, for every normalizer lift `m` of `w⁻¹`, a standard
   `K ⊆ J` with `M(K) = m⁻¹ M(I) m`. The statement page explains these
   premises.
   [Statement](RationalCorrectedFiltrationTargets.md)
   [Proof](RationalCorrectedGradedVanishingProof.md)

**Where the inner premises are discharged.** This module applies neither
theorem to any premise: both are passed whole to the reduction, whose proof
instantiates their quantified premises.

- Graded vanishing becomes the field `gradedVanishing` of
  `RationalCorrectedExactnessInputs`, which
  `rationalIsExactBeforeTerminal_of_inputs` (module
  `RationalCorrectedExactnessReduction`, called by
  `rationalCorrectedTheorem36_of_inputs`) applies. For the rational data and
  structural premises `hStandard`, `hInter`, `hRoots`, `hN`, `hZ`, `hU`, `hM`
  of the statement it proves, that theorem takes the Coxeter data
  `D := rootSpanPointCoxeterData i ν hN hZ hG hi hRoots hν` (module
  `RationalRootSpanCoxeterComparisons`), which supplies the finiteness of
  `Weyl i`, the matrix `D.matrix`, the system `D.system`, the root-length
  comparison `D.rootLength` and the Levi Weyl identification `D.leviWeyl`.
  The positive-simple-reflection comparison is
  `positiveSimpleReflectionComparison_of_rootLength` (module
  `RationalSuppliedCoxeterComparisons`) applied to `D.rootLength`.
- Renard VI.3.5 is passed to `rationalCuspidalExtractionInputs_of_wholeStatement`
  (module `RationalLeviInductionExclusionFromWhole`),
  `rationalSupportCategoryDecomposition_of_wholeStatement` (module
  `RationalSupportCategoryDecompositionFromWhole`) and
  `rationalLeviJacquetCuspidalRemainderSplitting_of_wholeStatement` (module
  `CuspidalSupport.RationalCuspidalInducedEmbeddingFromWhole`), which
  instantiate its premises. For example,
  `hasLeviCuspidalRemainderSplitting_of_wholeStatement` (module
  `CuspidalSupport.RationalLeviSplittingFromWhole`) applies it to a standard
  Levi scheme `Standard.leviScheme i ν (rootSet i ν I)`, regarded as a
  connected reductive group by `standardLeviScheme_isConnectedReductive`,
  with its maximal split torus `standardLeviTorusFactor`, the published
  local compactness, nonarchimedean and Hausdorff instances of its rational
  points, the standard-cocharacter statement, a relative root system of the
  Levi, and closed radicals from `isClosed_unipotent_of_isNonarchimedeanLocalField`.
- The last step of the reduction specializes the resulting
  `RationalCorrectedTheorem36Statement` to the canonical structural proofs
  listed above (`standardCocharacter`, `standardParabolicOrder`,
  `standardParabolicEndpoints`, `standardLeviIntersection`,
  `relativeRootSystem k G hG T i hi`, the canonical comparisons and the
  closedness and compact-limit proofs). So every premise of the two inputs
  that the final theorem needs is discharged by a published proof.

The universe arguments are written explicitly. The reduction requires Renard
VI.3.5 at carrier universe `max (u + 1) v` and graded vanishing at `.{u, v}`;
the two theorems hold at every pair of universes, so the term has type
`CanonicalRationalCorrectedTheorem36Statement.{u, v}` with no further argument.
The companion pages of the three modules describe their proofs.

## Dependencies

Declarations used by name in this module:
`CanonicalRationalCorrectedTheorem36Statement` (`CanonicalRationalComplexTargets`),
`canonicalRationalCorrectedTheorem36Reduction`
(`CanonicalRationalCorrectedTheorem36ReductionProof`),
`CuspidalSupport.rationalWholeCuspidalCategoryDecomposition`
(`CuspidalSupport.RationalWholeCuspidalDecompositionProof`) and
`rationalCorrectedGradedVanishing` (`RationalCorrectedGradedVanishingProof`).
The module imports exactly these three proof modules; the statement module is
imported through the reduction. Module names without a prefix are in
`Langlands.Representation.Aubert.General`; the prefix `CuspidalSupport.`
stands for `Langlands.Representation.CuspidalSupport.`.

### Transitive dependencies

The account below concerns the set of constants reachable from
`canonicalRationalCorrectedTheorem36` by repeatedly following the constants
that occur in types and values (including proofs of theorems, constructors of
inductive types and recursor rules). This set was computed in the Lean
environment of the Library with this module, together with the same sets for
the three theorems of the proof term. Apart from
`canonicalRationalCorrectedTheorem36` itself, every reachable constant is
reachable from one of the three. So the dependency accounts recorded on the
pages of the three theorems, and on the pages they cite, cover this theorem.

- **Langlands classification.** No reachable constant has a name containing
  `LanglandsClassification`, `LanglandsQuotient`, `Tempered` or `Zelevinsky`.
  No reachable constant of a module under `Langlands.Representation.Aubert`
  has a name containing `Duality`, `duality`, `Involution` or `involution`:
  the proof does not use the duality involution or the duality identities
  of Ban–Jantzen (2016), Theorem 4.2 (2)–(3), printed p. 159. The proof of
  that theorem uses Proposition 4.1 (3), printed p. 158, the equality of
  normalized inductions from conjugate standard Levi subgroups, whose proof
  relies on linear independence of characters, the Langlands classification
  and the geometric lemma.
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
  their dominant highest weight. All of them are reachable from Renard VI.3.5
  and from graded vanishing; `commutativeVectorClassification` is also
  reachable from the reduction. None of them classifies smooth complex
  representations of the rational-point group.
- **Adjointness.** First adjointness,
  `Langlands.Aubert.General.FirstAdjointness.equiv`, is reached from the
  reduction and from graded vanishing, for a semidirect decomposition with
  closed radical satisfying `IsUnimodularModulus` in a locally compact
  nonarchimedean group, with no finite-length or quotient-compactness
  requirement. No reachable constant has a name containing `SecondAdjoint` or
  `secondAdjoint`.
- **Geometric lemma (Renard VI.5.1).** It is reached from the reduction and
  from graded vanishing, through the cuspidal Jacquet-factor extraction: the
  rational filtration `exists_pointInducedJacquetGeometricFiltration` (module
  `RationalInducedJacquetGeometricFiltration`) and the closed-subgroup
  filtration `Langlands.Geometric.closedSubgroupMackeyFiltration`
  (Bernstein–Zelevinsky 1977, 5.2). Their scopes are recorded on the page of
  graded vanishing; neither has an admissibility or length condition. It is
  not reached from Renard VI.3.5.
- **Character independence.** The character-independence theorems reached
  are Mathlib's `linearIndependent_monoidHom` (Dedekind: monoid
  homomorphisms into a commutative ring that is an integral domain are
  linearly independent) and its algebra-homomorphism specializations
  `linearIndependent_algHom_toLinearMap` and `linearIndependent_toLinearMap`,
  with integral-domain codomains. They are reachable from each of the three
  theorems. No theorem on linear independence of characters of smooth
  representations is used.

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
Section 4, printed pp. 160–162, as described on the pages of the reduction and
of graded vanishing. Renard VI.3.5 is the first decomposition of the theorem
of VI.3.5 in David Renard, *Représentations des groupes réductifs p-adiques*
(`renard-2026-representations-groupes-reductifs-padiques`), as cited on its
page. Aubert's Proposition 3.2 and the original proof of Théorème 3.6 are not
used. This module adds no translation of the literature; the statement's page
records the source correspondence. The target pair and every pair it imports
are unchanged.
