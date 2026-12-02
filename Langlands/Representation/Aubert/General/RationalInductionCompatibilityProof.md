# Aubert duality commutes with standard-Levi induction on rational points

The module `Langlands.Representation.Aubert.General.RationalInductionCompatibilityProof`
proves

```
theorem Langlands.Aubert.General.RationalPointFamily.rationalInductionCompatibility :
    RationalInductionCompatibilityStatement.{u, v}
```

the whole unapplied proposition of
`Langlands.Representation.Aubert.General.RationalInductionTarget`
([statement](RationalInductionTarget.md)), with independent universe
parameters `u` and `v` and no theorem parameters of its own. The statement's
Lean/Markdown pair and the pairs it imports are unchanged.

## What is proved

Take a nonarchimedean local field `k` of any characteristic, a connected
reductive group scheme `G` over `k`, a maximal split torus `i : T ⟶ G` and a
generic cocharacter `ν`, with the topology `pointTopology` on
`RationalPoint k G.X` and every premise displayed in the statement. For every
standard subset `J` of the literal simple roots `SimpleRoot i ν`, including
`J = ∅`, the full set and the empty simple-root type,

`D_G ∘ i_J = i_J ∘ D_(L_J)`

as integer-linear maps between exact finite-length Grothendieck groups, whose
relations are all actual short exact sequences of finite-length objects at
carrier universe `max (u + 1) v`. Here `i_J` is `inductionK0` of the actual
normalized induction functor for `J`, `D_G` is `rationalAlternatingOperator`,
the unadjusted sum `∑_I (-1)^|I| i_I r_I`, and `D_(L_J)` is
`rationalLeviAlternatingOperator` inside the closed subgroup `levi i ν J`. Its
labels are `Finset J` and its parabolic, Levi and radical families are the
`subgroupOf` restrictions at `leviIndex J I` of the ambient standard families.
There is no rank sign. Groups may be nonsplit or non-quasisplit.

## Proof

The proof is one application:

```
rationalInductionCompatibility_of_expansion_and_inducedWeyl.{u, v}
  ⟨rationalGeometricK0Expansion.{u, v}, rationalInducedK0WeylConjugacy.{u, v}⟩
```

- `rationalInductionCompatibility_of_expansion_and_inducedWeyl` (module
  `RationalInductionK0Assembly`, [page](RationalInductionK0Assembly.md))
  proves `RationalInductionAssemblyPremises.{u, v} →
  RationalInductionCompatibilityStatement.{u, v}`. The premise is the
  conjunction of `RationalGeometricK0ExpansionStatement.{u, v}` and
  `RationalInducedK0WeylConjugacyStatement.{u, v}`.
- `rationalGeometricK0Expansion` (module `RationalGeometricK0Expansion`,
  [page](RationalGeometricK0Expansion.md)) proves the first conjunct.
- `rationalInducedK0WeylConjugacy` (module `RationalInducedWeylConjugacyProof`,
  [page](RationalInducedWeylConjugacyProof.md)) proves the second.

Both conjuncts are used at the universes `u, v` of the target. Inside its
proof, `rationalInducedK0WeylConjugacy` applies its finite-length
admissibility and generic-isomorphism inputs at carrier universe
`max (u + 1) v`.

### The assembly

The proof of `rationalInductionCompatibility_of_expansion_and_inducedWeyl`
introduces every binder of the target and installs `pointTopology` and the
finiteness of the simple roots from `HasRelativeRootSystem`.

1. `rationalWeylComparison` gives the normalizer and centralizer comparisons.
   `rootSpanPointCoxeterData` builds the finite Coxeter system of the actual
   point Weyl group with its root-sign length law, and
   `positiveSimpleReflectionComparison_of_rootLength` gives the positive
   simple-reflection comparison for it.
2. `pointSourceIntersectionIdentities` derives the source subgroup identities
   from `StandardCocharacterStatement` and `StandardLeviIntersectionStatement`.
   `geometricIntersectionDecompositions_of_pointSource` and
   `geometricTermFiniteLength_of_pointSource` give the decompositions and
   finite-length data of the intersection terms.
   `standardParabolicFiniteLength` and `standardLeviParabolicFiniteLength`
   derive exactness of the ambient and restricted functors from the target's
   closedness, continuity, compact-limit and finite-length-preservation
   premises.
3. The geometric expansion is applied to these terms. A section of the
   normalizer quotient is chosen by quotient surjectivity. For each minimal
   double-coset representative, `pointSourceIntersectionConjugationMembership`
   gives the inverse-conjugation membership equivalence between the two fine
   standard Levis, and the induced Weyl identity is applied to them.
4. `pointSourceInducedGeometricTermK0_eq` (module `RationalPointInducedTerm`)
   identifies each induced geometric term with the corresponding induced Levi
   alternating term. It uses induction in stages, `standardInductionStagesIso`
   (module `RationalInductionStages`), the rational case of
   `normalizedInductionStagesIso` with the modulus identity
   `standardJacquetModulus_stages`, together with
   `inducedStandardIntersectionTermK0_eq`.
5. `inductionCompatibility_of_geometricExpansion` (module
   `InductionK0Assembly`) sums these terms with the finite signed-intersection
   identity `Group.RelativeWeylIndexing.signedIntersectionSum_eq_sum_subtype`,
   which rests on `solomonCancellation_proof`, and with
   `sum_inducedLeviAlternatingTerm`. Unfolding the two rational operators
   gives the target equation.

## Representation-theoretic dependencies

The dependencies below are those recorded, declaration by declaration, on the
paired pages of the three declarations applied above.

- **Geometric lemma.** `rationalGeometricK0Expansion` is the geometric lemma
  on exact K₀ for the standard parabolics of the rational points: `r_I ∘ i_J`
  is the sum of the normalized intersection terms over the minimal
  representatives. Its proof builds the support filtration from the
  closed-subgroup Mackey filtration and uses
  `GroupScheme.standardParabolicPointsStatement_proof` for the parabolic
  double cosets. The proof of `rationalInducedK0WeylConjugacy` uses
  `RepresentedParabolic.representedGeometricLemma` for arbitrary represented
  rational parabolic pairs on the full smooth categories, and its same-Levi
  supercuspidal case `leviJacquetInductionSupercuspidalFiltration`.
- **Adjointness.** The assembly and the expansion use none. The proof of
  `rationalInducedK0WeylConjugacy` uses first adjointness
  `FirstAdjointness.equiv` and its represented forms
  `leviFrobeniusReciprocity` and `leviFirstAdjointnessAdjunction`, and second
  adjointness `RepresentedParabolic.leviSecondAdjointness`, which is
  `i_P ⊣ r_{\bar P}` for opposite represented parabolics with a common Levi.
- **Character independence.** The assembly and the expansion use none; the
  cancellation of Haar corrections in the expansion detects rational
  characters of tori algebraically. The proof of
  `rationalInducedK0WeylConjugacy` uses the distribution characters on the
  ambient group: `Character.exactK0CharacterRealization`,
  `Character.distributionShortExactAdditivity`,
  `Character.exactK0CharacterInjectivity`,
  `SmoothRep.irreducibleGrothendieckStatement` and
  `Character.finiteFamilyLinearIndependence`, the linear independence of the
  characters of finitely many pairwise inequivalent irreducible admissible
  objects.
- **Cuspidal support and admissibility.** The assembly and the expansion use
  none. The proof of `rationalInducedK0WeylConjugacy` uses
  `rationalPointsFiniteLengthAdmissible` and
  `dynamicLeviFiniteLengthAdmissible`, both resting on
  `CuspidalSupport.rationalPointsIrreducibleAdmissible` (admissibility of
  irreducible smooth representations, Jacquet's theorem), and
  `leviCuspidalEmbedding` (Renard VI.2.1), the embedding of an irreducible
  smooth representation into the normalized induction of an irreducible
  supercuspidal representation of the Levi of an actual represented
  parabolic.
- **Langlands classification.** The assembly and the expansion use none. The
  proof of `rationalInducedK0WeylConjugacy` uses cuspidal embeddings, root
  chamber and exponent calculations and coroot face existence, and no
  classification by Langlands quotients.

The theorem depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Source

Anne-Marie Aubert (1995), `aubert-1995-duality`, Definition 1.5 and the first
equation of Theorem 1.7(2), printed pp. 2181–2183. The Weyl conjugacy of
induction used here corresponds to Aubert's identity (1.2), printed p. 2181,
and to D. Ban and C. Jantzen (2016), `ban-jantzen-2016-duality`,
Proposition 4.1(3), printed p. 158. The implemented route follows the pages
linked above. Aubert's Proposition 3.2 and its application are not used.
