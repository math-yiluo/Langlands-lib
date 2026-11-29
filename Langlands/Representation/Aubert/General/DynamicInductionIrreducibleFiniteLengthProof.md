# Finite length of the actual dynamic normalized induction of irreducibles: proof

Module `Langlands.Representation.Aubert.General.DynamicInductionIrreducibleFiniteLengthProof`,
namespace `Langlands.Aubert.General`.

The theorem `dynamicInductionIrreducibleFiniteLength` proves the proposition
`DynamicInductionIrreducibleFiniteLengthStatement.{u, uV}`
([statement](IrreducibleInductionFiniteLengthStatement.md)), the Lemma of
Renard VI.6.2 for the actual dynamic parabolics. The theorem has no
hypotheses. Its universe parameters are `u` (field and group) and `uV`
(carrier of the inducing representation), and they are independent.
`#print axioms dynamicInductionIrreducibleFiniteLength` lists only `propext`,
`Classical.choice` and `Quot.sound`.

## What is proved

The proposition quantifies over the following data.

- every field `F : Type u` with `[ValuativeRel F] [TopologicalSpace F]` and
  `[IsNonarchimedeanLocalField F]`, so every nonarchimedean local field, in
  every characteristic;
- every group scheme `G` over `Spec F` with `hG : IsConnectedReductive G`;
- every cocharacter `χ : 𝔾_m ⟶ G`, including those with `P(χ) = G`;
- the canonical topology `rationalPointTopology F G.X` on
  `G(F) = RationalPoint F G.X`, and the hypotheses
  `[LocallyCompactSpace G(F)]`, `[NonarchimedeanGroup G(F)]` and
  `hU : IsClosed U(χ)(F)` that type the functor;
- every smooth complex representation `A : SmoothRep.{0, u, uV} ℂ Z(χ)(F)`
  of the actual subgroup `Z(χ)(F) = (Dynamic.centralizer χ).carrier _` with
  `A.IsIrreducible`.

The conclusion is
`((normalizedInductionFunctor (dynamic_isSemidirectDecomposition χ _) hU).obj A).HasFiniteLength`:
the actual full-parabolic normalized induction of `A`, the functor that inflates
along `P(χ)(F) →* Z(χ)(F)`, twists by the Haar half-character
`HaarModulus.closedHalfCharacter` of `U(χ)(F)` on all of `P(χ)(F)` and takes
smooth induction, has finite length over the group algebra `ℂ[G(F)]`.

The proposition has no characteristic-zero, splitness, admissibility,
cuspidality or finite-dimension hypothesis. Transitivity, the geometric lemma,
the cuspidal embedding and finite length are not premises: each of them that
the proof uses is a Library theorem.

## The Lean proof

The proof is one term:

```lean
dynamicIrreducibleInductionFiniteLengthReduction.{u, uV}
  RationalPointFamily.rationalSupercuspidalInductionFiniteLength.{u, max (u + 1) uV}
```

It applies two Library theorems.

1. **The reduction.** `dynamicIrreducibleInductionFiniteLengthReduction`
   (module `DynamicIrreducibleInductionFiniteLengthReduction`, see
   [its page](DynamicIrreducibleInductionFiniteLengthReduction.md)) proves
   `DynamicIrreducibleInductionFiniteLengthReductionStatement.{u, uV}`, the
   implication

   ```lean
   RationalPointFamily.RationalSupercuspidalInductionFiniteLengthStatement.{u, max (u + 1) uV} →
     DynamicInductionIrreducibleFiniteLengthStatement.{u, uV}
   ```

   with no further hypothesis. It is the conditional reduction
   `dynamicInductionIrreducibleFiniteLength_of_standard_inputs`
   (module `DynamicIrreducibleInductionFiniteLength`) with its four structural
   hypotheses supplied by their Library proofs
   `GroupScheme.standardCocharacter`, `GroupScheme.standardLeviIntersection`,
   `GroupScheme.relativeRootSystem` and
   `BruhatTits.dynamicParabolicQuotientCompact`.
2. **The supercuspidal case.**
   `RationalPointFamily.rationalSupercuspidalInductionFiniteLength`
   (module `RationalSupercuspidalInductionFiniteLengthProof`, see
   [its page](RationalSupercuspidalInductionFiniteLengthProof.md)) proves
   `RationalSupercuspidalInductionFiniteLengthStatement.{u, uV'}` for every
   carrier universe `uV'`, with no hypotheses: the finite-length assertion of
   Renard, Théorème VI.5.4, for irreducible `IsLeviCuspidal` representations of
   the actual standard Levis, with the same full-parabolic normalized
   induction. Here it is instantiated at `uV' = max (u + 1) uV`, the universe
   the reduction's premise asks for.

**Universes.** The reduction's premise is at carrier universe
`max (u + 1) uV` because the standard construction in
`DynamicIrreducibleInductionFiniteLength` lifts the carrier of the inducing
representation to that universe before it applies the cuspidal embedding.
Since the supercuspidal theorem is universe-polymorphic in its carrier
universe, the instantiation is exact, and the conclusion is at the original
carrier universe `uV`.

## How the imported reduction works

For orientation only (the pages of `DynamicIrreducibleInductionFiniteLength`
and `StandardIrreducibleInductionFiniteLength` give the details): the
reduction chooses a standard presentation of `χ`
(`dynamicStandardPresentation`) and identifies `P(χ)(F)`, `Z(χ)(F)` and
`U(χ)(F)` with the actual standard parabolic, Levi and radical of one index,
by equalities of subgroups. It lifts the carrier of `A` to
`max (u + 1) uV`. Inside the standard Levi of index `K`,
`exists_cuspidal_embedding_in_levi` (the Corollaire of Renard VI.2.1) embeds
the lifted representation into the inside-Levi normalized induction of an
irreducible `IsLeviCuspidal` representation `σ` of the standard Levi of index
`leviIndex K I` for some `I : Finset K`. This Levi is contained in the
original one, and equality is allowed: `leviIndex K Finset.univ = K`, and
when `K` is empty, as for a split torus, equality is the only choice. The
full-parabolic induction
of `σ` to `G(F)` has finite length by the supercuspidal case, and the actual
induction-in-stages isomorphism `standardInductionStagesIso_of_standardData`
(Renard VI.1.4), stated for the same full-parabolic Haar normalization at both
stages, transfers this finite length to the full-parabolic induction of the
inside-Levi induction of `σ`. The universe-lift equivalence from `A` to its
lift, composed with the coefficient embedding, is an injective intertwiner
into the inside-Levi induction of `σ`. Applying `normalizedInductionMap` to
this composite gives an injective intertwiner
(`normalizedInductionMap_injective`) from the induction of `A` into the
finite-length representation above, and finite length passes to the source
along it (`IsFiniteLength.of_injective`).

So every comparison the route needs, between the dynamic and the standard
subgroups, between the induction in stages and the full-parabolic induction,
and between the carrier universes, is a theorem inside the imported
modules; none is a premise.

## Relation to the source

Source: David Renard, *Représentations des groupes réductifs p-adiques*,
French version dated 9 July 2026, registered as
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`;
§VI.6.2, Lemme and its proof, printed p. 178 / PDF p. 184.

Renard proves the Lemma in two steps: Théorème VI.5.4 (printed pp. 173–174 /
PDF pp. 179–180) for a supercuspidal `τ`, and in general the embedding of `τ`
into an induction from a supercuspidal representation (Corollaire of VI.2.1,
printed p. 139 / PDF p. 145), together with exactness of `i^G_P` (VI.1.2,
printed pp. 135–136 / PDF pp. 141–142) and transitivity (Lemme of VI.1.4,
printed p. 137 / PDF p. 143). The implemented proof has the same shape: the
supercuspidal case is the cited Library theorem, and the embedding and
transitivity steps are carried out for the actual standard families inside the
imported reduction. Instead of exactness of the whole functor, the final step
uses only that the induction of an injective intertwiner is injective and
that a submodule of a finite-length module has finite length.

The comparisons between the dynamic presentation and Renard's parabolic
subgroups `P = MN`, and between the Library's full-parabolic twist and
Renard's Levi-inflated twist `δ_P^{-1/2}`, are discussed on the
[statement page](IrreducibleInductionFiniteLengthStatement.md). They concern
the reading of the statement; the proof needs neither, because it proves the
statement for the actual Library functor and actual dynamic subgroups.
