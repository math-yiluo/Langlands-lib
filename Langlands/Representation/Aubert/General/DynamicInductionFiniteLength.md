# Finite length of the actual dynamic normalized induction

Module `Langlands.Representation.Aubert.General.DynamicInductionFiniteLength`,
namespace `Langlands.Aubert.General`.

The theorem `dynamicInductionFiniteLength` proves exactly the published
proposition `DynamicInductionFiniteLengthStatement.{u, uV}`
([statement](PrerequisiteStatements.md)), Renard VI.6.2: normalized parabolic
induction preserves finite length. The theorem has no hypotheses. Its binders
are those of the statement: every nonarchimedean local field `F : Type u`, every
connected reductive `G` over `Spec F` and every cocharacter `χ`, the pinned
identity-test topology `rationalPointTopology F G.X`, the instances
`LocallyCompactSpace` and `NonarchimedeanGroup` on `G(F)`, and closedness `hU`
of `U(χ)(F)`. The conclusion is `SmoothRep.PreservesFiniteLength` of the actual
functor `normalizedInductionFunctor.{u, uV}` of the decomposition
`P(χ)(F) = Z(χ)(F) ⋉ U(χ)(F)` given by `dynamic_isSemidirectDecomposition`. The
field and group universe `u` and the representation carrier universe `uV` are
independent; the induced representations have carrier universe `max u uV`. The
proof uses only `propext`, `Classical.choice` and `Quot.sound`.

The module also proves `dynamicInductionFiniteLength_of_irreducible`: the
irreducible case `DynamicInductionIrreducibleFiniteLengthStatement.{u, uV}` (the
Lemma of Renard VI.6.2) implies `DynamicInductionFiniteLengthStatement.{u, uV}`,
with the same binders and universes.

## The Lean proof

The closed theorem is the term

```
dynamicInductionFiniteLength_of_irreducible
  (dynamicIrreducibleInductionFiniteLengthReduction.{u, uV}
    RationalPointFamily.rationalSupercuspidalInductionFiniteLength.{u, max (u + 1) uV})
```

Read from the inside out, it uses the following published theorems.

1. **Supercuspidal induction (Renard VI.5.4).**
   `RationalPointFamily.rationalSupercuspidalInductionFiniteLength`
   (module `RationalSupercuspidalInductionFiniteLengthProof`) proves
   `RationalSupercuspidalInductionFiniteLengthStatement` without hypotheses:
   on the actual standard rational-point families, the normalized induction of
   an irreducible `IsLeviCuspidal` representation of a standard Levi has finite
   length. It is taken here at carrier universe `max (u + 1) uV`. Its proof goes
   through the joint special compact basis, the actual geometric filtration of
   induced Jacquet modules, the exclusion of cuspidal subquotients from proper
   inner inductions, Jacquet detection and exactness of the Jacquet functors;
   its companion page describes that proof.
2. **Irreducible case (Renard VI.6.2, Lemme).**
   `dynamicIrreducibleInductionFiniteLengthReduction` (module
   `DynamicIrreducibleInductionFiniteLengthReduction`) proves that the
   statement of step 1 at carrier universe `max (u + 1) uV` implies
   `DynamicInductionIrreducibleFiniteLengthStatement.{u, uV}`. It applies
   `dynamicInductionIrreducibleFiniteLength_of_standard_inputs` with the
   published proofs `GroupScheme.standardCocharacter`,
   `GroupScheme.standardLeviIntersection`, `GroupScheme.relativeRootSystem` and
   `BruhatTits.dynamicParabolicQuotientCompact`. That theorem chooses a standard
   presentation of the dynamic triple (`dynamicStandardPresentation`), embeds
   the irreducible representation into a normalized induction from irreducible
   cuspidal data of a standard Levi of the inducing Levi, possibly the whole
   inducing Levi (`exists_cuspidal_embedding_in_levi`, Renard VI.2.1; its
   witness `leviIndex K I` ranges over all `I : Finset K`, and the full index
   `I = Finset.univ` gives the whole inducing Levi, which covers a cuspidal
   representation), and
   identifies the induction of that ambient representation with an induction
   from that Levi by the standard induction-in-stages isomorphism
   `standardInductionStagesIso_of_standardData`. That induction has
   finite length by step 1. The induction of the original representation maps
   injectively into it, because normalized induction preserves injections
   (`normalizedInductionMap_injective`), so it has finite length
   (`IsFiniteLength.of_injective`).
3. **Exactness.** `dynamicInductionExactness` (module
   `DynamicInductionExactness`) proves `DynamicInductionExactnessStatement.{u, uV}`:
   for the same binders, the same functor sends short exact sequences of
   finite-length representations to short exact sequences.
4. **Induction on length.** `SmoothRep.preservesFiniteLength_of_irreducibles`
   (module `Langlands.Representation.Smooth.FiniteLengthInduction`) proves that a
   functor between smooth representation categories which preserves short exact
   sequences of finite-length objects and sends irreducible objects to
   finite-length objects preserves finite length. Its proof is an induction on
   the group-algebra length of the input.

`dynamicInductionFiniteLength_of_irreducible` introduces the binders of the
target, sets up the affineness of `G` and the topology `rationalPointTopology`
exactly as the statement does, and applies step 4 to the functor with step 3 and
the given irreducible case. The closed theorem feeds it the irreducible case of
step 2 applied to step 1.

## Premises and normalization

No representation-theoretic proposition is a premise: the irreducible case,
supercuspidal finite length, the cuspidal embedding, induction in stages, the
geometric lemma, admissibility, classification and unimodularity are not assumed.
Each of the theorems above is closed or is an implication whose antecedent is
supplied by the previous step.

Throughout, the functor is the published `normalizedInductionFunctor`, twisted by
the half Haar modulus of conjugation on `U(χ)(F)` evaluated on all of `P(χ)(F)`.
Steps 3 and 4 apply directly to that functor. Step 2 transports the same functor
along literal equalities of the dynamic and standard subgroups of `G(F)`, and
the stages isomorphism and step 1 use the same full-parabolic normalization. The
stages and first-adjointness proofs use `closedHalfCharacter_eq_comp_projection`
to factor the parabolic half-character through the Levi projection. They derive
the required radical unimodularity from compact-subgroup limits
(`isUnimodularModulus_of_isLimitOfCompactSubgroups`).

## Relation to the source

Source: David Renard, *Représentations des groupes réductifs p-adiques*, French
version dated 9 July 2026, registered as
`renard-2026-representations-groupes-reductifs-padiques` (PDF page = printed
page + 6).

- VI.6.2 "Induction et longueur finie", printed p. 178 (PDF p. 184). The opening
  paragraph announces that `i_P^G` preserves finite-length modules. The Lemme
  states that `i_P^G(τ, E)` has finite length for every irreducible `τ`. Its
  proof treats the supercuspidal case by Théorème VI.5.4, and the general case
  by embedding `τ` into `i_{P'}^M(ρ)` with `ρ` irreducible supercuspidal
  (Corollaire VI.2.1), exactness of `i_P^G` and transitivity of induction.
- VI.5.4, printed pp. 173–174 (PDF pp. 179–180): the induction of an
  irreducible supercuspidal representation has finite length.

Steps 1 and 2 follow the proof of the Lemme. Renard leaves the passage from the
Lemme to the opening assertion implicit; here it is steps 3 and 4, an induction
on length using exactness.
