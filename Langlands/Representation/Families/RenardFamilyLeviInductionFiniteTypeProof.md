# Renard VI.10.7, Variant, last sentence: proof

Module `Langlands.Representation.Families.RenardFamilyLeviInductionFiniteTypeProof`,
namespace `Langlands.Renard.AlgebraicFamily`.

## What is proved

The theorem

```lean
theorem familyLeviInductionFiniteType : FamilyLeviInductionFiniteTypeStatement.{u', uB', uE'}
```

proves the unchanged statement `FamilyLeviInductionFiniteTypeStatement` of the module
`Langlands.Representation.Families.RenardFamilyFiniteTypeStatements`
([RenardFamilyFiniteTypeStatements](RenardFamilyFiniteTypeStatements.md)) at its own
universe parameters `u'` (the field `k` and the group schemes), `uB'` (the coefficient
algebra `B`) and `uE'` (the carrier `E`), which are arbitrary and independent. It takes no
hypotheses; its axioms are `propext`, `Classical.choice` and `Quot.sound`.

The statement is the last sentence of the Variant in David Renard, *Représentations des
groupes réductifs p-adiques*, French edition dated 9 July 2026 (registered as
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`), VI.10.7, Variant,
printed p.217 / PDF p.223: "les foncteurs d'induction `i_P^G` préservent les `B`-modules de
type fini". In the Lean statement: for every nonarchimedean local field `k`, every connected
reductive `G` over `k` with the canonical topology on `G(F)` and any `LocallyCompactSpace`
and `NonarchimedeanGroup` instances for it, every actual rational parabolic `p : P ⟶ G` with
rational Levi `l : M ⟶ P` and geometric unipotent radical `r : U ⟶ P` such that
`subgroupMultiplication l r` is an isomorphism, every reduced Noetherian finitely generated
commutative `ℂ`-algebra `B`, and every smooth `B`-linear representation
`σ : Representation B (rationalPoints M) E` on a flat `B`-module `E`: if `σ.asModule` is
finitely generated over `MonoidAlgebra B (rationalPoints M)`, then the carrier of the
normalized family induction `leviInducedRepresentation p l r hp hr hl hmul σ` is finitely
generated over `MonoidAlgebra B (rationalPoints G)`.

## The proof

The proof is one term:

```lean
familyLeviInductionFiniteType_of_leviInductionFiniteType
  Langlands.Aubert.General.RepresentedParabolic.leviInductionFiniteType.{u', uE'}
```

It combines two theorems of the Library.

1. `Langlands.Renard.AlgebraicFamily.familyLeviInductionFiniteType_of_leviInductionFiniteType`
   (module `Langlands.Representation.Families.RenardFamilyLeviInductionFiniteTypeReduction`,
   page [RenardFamilyLeviInductionFiniteTypeReduction](RenardFamilyLeviInductionFiniteTypeReduction.md))
   proves `FamilyLeviInductionFiniteTypeStatement.{u, uB, uE}` from the complex VI.7.5
   Theorem `LeviInductionFiniteTypeStatement.{u, uE}`, which is its only premise. Its route:
   the complex span `W` of the `M(F)`-translates of finitely many `B[M(F)]`-generators of `E`
   is a finitely generated smooth complex representation of `M(F)` whose carrier spans `E`
   over `B`. The complex Theorem makes the complex normalized induction of `W` finitely
   generated over `ℂ[G(F)]`. Composition with the inclusion `W ⊆ E` maps it
   `G(F)`-equivariantly into the family induction of `σ`; the two normalizing characters
   agree by `closedHalfCharacter_eq_comp_projection`. Because `P(F)\G(F)` is compact, the
   image of this map spans the family induction over `B`: a function fixed by a compact open
   `K'` is determined by its values on a finite set of representatives of `P(F)\G(F)/K'`,
   and averaging over the compact open subgroups `P(F) ∩ x K' x⁻¹`, which commutes with `B`,
   writes each value as a `B`-combination of suitably fixed vectors of `W`. Finite generation
   then passes from the complex induction of `W` to the family induction of `σ`.
2. `Langlands.Aubert.General.RepresentedParabolic.leviInductionFiniteType :
   LeviInductionFiniteTypeStatement.{u, v}` (module
   `Langlands.Representation.Exponents.LeviInductionFiniteTypeProof`, page
   [LeviInductionFiniteTypeProof](../Exponents/LeviInductionFiniteTypeProof.md)) proves the
   complex VI.7.5 Theorem (printed p.187 / PDF p.193) without hypotheses, for arbitrary and
   independent universes `u` and `v`.

The complex Theorem is used at the universe pair `(u', uE')`: the field and the group points
live in `Type u'`, and the complex representation `W` to which the reduction applies it has
its carrier in `Type uE'`, the universe of `E`.

## Hypotheses not used

The reduction uses neither `Module.Flat B E` nor the hypotheses `IsNoetherianRing B`,
`Algebra.FiniteType ℂ B` and `IsReduced B`, which the statement keeps because they are part
of Renard's definition of `(G, B)`-modules. Renard derives the sentence from the
`(G, B)`-version of the VI.10.7 Theorem and Proposition; the implemented proof does not use
them and goes through the complex VI.7.5 Theorem instead.
