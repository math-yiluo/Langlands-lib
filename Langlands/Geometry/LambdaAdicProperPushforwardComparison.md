# The proper pushforward comparison for `ℚ̄_ℓ`-coefficients

This module proves `ProperPushforwardComparisonStatement` (module
`Langlands.Geometry.LambdaAdicCohomologyPullbackReduction`) as the theorem
`properPushforwardComparisonStatement`.

Let `k` be a finite field, `Ω` an algebraic closure of `k`, and `ℓ` a prime different from the
characteristic of `k`. Let `X` be a separated scheme of finite type over `Ω` that is proper,
and let `a_X = (toPoint X.base).left` be its structure morphism. The statement asks for two
things.

- `properPushforwardIso X i` is an isomorphism, natural in the bounded constructible
  `ℚ̄_ℓ`-complex `M`, between compactly supported pro-étale cohomology
  `proEtaleCohomology ℓ X i` (`Hⁱ` of `Ra_{X,!} M`) and `pushforwardCohomology ℓ X i`
  (`Hⁱ` of `Ra_{X,*} M`).
- For a proper `g : Y ⟶ X`, these isomorphisms carry the proper pullback
  `proEtalePullback ℓ g M` to `pushforwardPullback g`. The latter is applied to the
  identification `ι (Lg^* M) = Lg^* (ι M)` (`boundedConstructibleUpperStarCompatibility`) and
  is built from the unit of `Lg^* ⊣ Rg_*` and the composition isomorphism
  `Ra_{X,*} Rg_* ≅ Ra_{Y,*}`.

For a proper morphism `f`, `Rf_!` is `Rf_*` by the construction of `Rf_!` (SGA 4, Exposé XVII).
For λ-adic cohomology see Deligne, *Rapport sur la formule des traces*, SGA 4½, 2.9–2.11; for
`ℚ̄_ℓ`-coefficients on the
pro-étale site see Bhatt–Scholze, *The pro-étale topology for schemes*, §6.8. Here the
compatibility is a coherence between isomorphisms of the six-functor formalism of the
`weil-conjectures` package, and the proof is a diagram chase among them.

## Definitions

- `properPushforwardIso X i` is `boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ a_X`
  (`Ra_{X,!} ≅ Ra_{X,*}` on bounded constructible complexes), whiskered by `pointGrade ℓ Ω i`.
- `properPushforwardComparison ℓ Ω : ProperPushforwardComparison ℓ Ω` has these isomorphisms as
  `iso` and `properPushforwardIso_pullback` as `pullback`.

## The proof

Write `Λ = Profinite.padicAlgClRingObj ℓ`.

1. `rightDerivedLowerStarComp_hom_app_eqToIso`. For `p ≫ q = pq`, the composition isomorphism
   `Rq_* Rp_* ≅ R(p ≫ q)_*` (`rightDerivedLowerStarComp`), followed by the cast along the
   equation, is the inverse of the conjugate (`conjugateIsoEquiv`) of
   `leftDerivedUpperStarCompOfEq` along the adjunctions `Lh^* ⊣ Rh_*`. The proof substitutes the
   equation and unfolds the definitions with `simp`.
2. `derivedPushforwardPullback_eq_conjugate`. This rewrites `derivedPushforwardPullback g a` with
   step 1, for `p = g.left` and `q = a_X`.
3. `lowerShriekComp_inv_app_eq`. Through the isomorphisms `Rh_! ≅ Rh_*`, the inverse of the
   composition isomorphism `R(f ≫ a)_! ≅ Rf_! ⋙ Ra_!` is the composition isomorphism of
   pushforwards. This is the package lemma
   `boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl_comp`, rearranged by cancelling an
   isomorphism.
4. `lowerShriekIsoLowerStar_compOfEq` and `lowerShriekIsoLowerStar_toPoint_comp`. Let
   `f ≫ a = b`, as for `g ≫ a_X = a_Y`. Then `Ra_! Rf_* ≅ Ra_* Rf_* ≅ Rb_*` agrees with
   `Ra_! Rf_* ≅ Ra_! Rf_! ≅ Rb_! ≅ Rb_*`. The proof substitutes the equation and uses step 3 and
   the naturality of `Ra_! ≅ Ra_*`. The case of `a_X` uses
   `boundedConstructibleLowerShriekCompToPoint_hom_app`.
5. `lowerShriekIsoLowerStar_proEtalePullback`. This step works with bounded constructible
   complexes. The isomorphism `Ra_{X,!} ≅ Ra_{X,*}` at `M` is followed by `Ra_{X,*}` of the
   unit `M ⟶ Rg_* Lg^* M` and by the composition isomorphism `Ra_{X,*} Rg_* ≅ Ra_{Y,*}`. This
   composite equals `proEtalePullback ℓ g M` followed by `Ra_{Y,!} ≅ Ra_{Y,*}`. The proof unfolds
   `proEtalePullback`, which is `Ra_{X,!}` of the unit, then `Ra_{X,!}` of
   `(Rg_! ≅ Rg_*)⁻¹`, then `Ra_{X,!} Rg_! ≅ Ra_{Y,!}`. It then combines step 4 at `Lg^* M`
   with the naturality of `Ra_{X,!} ≅ Ra_{X,*}` along the unit. The lemma
   `lowerShriekIsoLowerStar_proEtalePullback_aux` does this rewriting with the isomorphisms
   and the adjunction abstracted as variables, which keeps elaboration small.
6. `unit_comp_map_upperStarCompatibility_inv`. The identification `ι (Lg^* M) = Lg^* (ι M)`
   is an identity morphism, so `Rg_*` of it after the unit is the unit.
7. `lowerShriekIsoLowerStar_derivedPushforwardPullback` passes to the derived category. It
   takes the underlying morphisms in step 5 and expands the bounded constructible
   pushforward, unit and composition isomorphism into their derived forms with the package
   lemmas `boundedConstructibleLowerStar_map_hom`,
   `boundedConstructibleUpperStarLowerStarAdjunction_unit_app_hom'` and
   `boundedConstructibleLowerStarCompOfEq_hom_app_hom`. It rewrites the goal with steps 2
   and 6 and closes it with `align_exact`.
8. `properPushforwardIso_pullback` applies `gradedHom ℓ Ω (-i)` to step 7.
9. `properPushforwardComparisonStatement` puts in the instances `Fact (ringChar Ω).Prime` and
   `Fact (ringChar Ω ≠ ℓ)` and gives `properPushforwardComparison ℓ Ω`.

## The tactic `align_exact`

`derivedPushforwardPullback` and `pushforwardCohomology` store some of their proofs as
auxiliary constants, and a goal stated in this module has the same proofs written out.
Proofs are definitionally irrelevant, but the kernel compares the two morphisms as
compositions. It unfolds the compositions before it reaches the proofs, and the unfolding
does not end in reasonable time.

`align_exact t` walks the goal and the type of `t` in parallel. It collects the closed proof
subterms where they differ (`AlignExact.collectProofPairs`, in the namespace
`Langlands.Geometry.LambdaAdicRealization.AlignExact`). It replaces each such proof in the goal by
the corresponding proof in the type of `t`, along `congrArg motive (proof_irrel _ _)`, and then
closes the goal with `t`. The remaining differences agree by unfolding, which the kernel
checks quickly. These are instance paths and `Spec Ω` against `(point Ω).left`. Steps 2 and 7
use it.

All declarations of the module pass the kernel check. `properPushforwardComparisonStatement`
depends on the axioms `propext`, `Classical.choice` and `Quot.sound` only.
