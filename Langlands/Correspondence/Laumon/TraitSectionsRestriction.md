# The restriction from derived sections to the closed stalk on the origin trait

This module works on the henselian end trait `T` with origin `FourierEnd.zero`
over a field `k`, with structural map `b : T ⟶ Spec k` (`endTraitBase`),
rational closed point `i : Spec k ⟶ T` (`endClosedPoint`) and generic open
immersion `j : η ⟶ T` (`puncturedEndToTrait`). The coefficients are any
commutative ring object `Λ` in condensed abelian groups.

The module `TraitSpecialization` defines the restriction
`traitSectionsRestriction : Rb_* K ⟶ Li^* K` from the counit of
`Lb^* ⊣ Rb_*` and the identification `Li^* Lb^* ≅ 𝟭` coming from `i ≫ b = 𝟙`
(`traitClosedPullbackIso`). The first arrow `Lb^* Li^* K ⟶ K` of the
specialization triangle of Fu (2014), Lemma 4.1 (printed pp. 112–113), is
defined there as the adjoint of the inverse of this restriction
(`traitSpecializationMap`), so the restriction must be invertible. This module
reduces that invertibility to a single vanishing statement and does not prove
the vanishing statement.

## The vanishing statement

- `TraitLowerShriekSectionsVanishing k Λ`: for every complex `G` on the generic
  point `η`, the derived direct image `Rb_*` of the extension by zero `Dj_! G`
  is zero. In words: derived sections over the henselian trait of a complex
  extended by zero from the generic point vanish.

## The reduction

- `isIso_traitSectionsRestriction_of_isZero`: for a complex `K` on `T`, if
  `Rb_*(Dj_! Lj^* K)` is zero, then `traitSectionsRestriction Λ K` is an
  isomorphism.
- `isIso_traitSectionsRestriction_of_traitLowerShriekSectionsVanishing`: under
  `TraitLowerShriekSectionsVanishing k Λ`, `traitSectionsRestriction Λ K` is an
  isomorphism for every complex `K` on `T`. This is the previous theorem at
  `G = Lj^* K`.

## The proof

Write `F = Lb^*`, `G = Rb_*`, `P = Li^*`, `Q = Ri_*` and `e : P F ≅ 𝟭` for
`traitClosedPullbackIso`. The restriction is `ρ_K = e⁻¹ ≫ P(ε_K)`, where `ε` is
the counit of `F ⊣ G`. Three private lemmas about adjunctions do the work.

1. `isIso_restriction_comp_counit`: for every object `N`,
   `ρ_{Q N}` followed by the counit of `P ⊣ Q` at `N` is an isomorphism. The
   inverses of `e` form a natural isomorphism `α : 𝟭 ⟶ F ⋙ P` (naturality is
   `traitClosedPullbackIso_inv_naturality`); its conjugate under the composite
   adjunction `P F ⊣ G Q` and the identity adjunction (`conjugateEquiv`) is
   again an isomorphism, and its component at `N` is this composite
   (`conjugateEquiv_apply_app`, `Adjunction.comp_counit_app`).
2. `isIso_restriction_of_isIso_map`: if `u : K ⟶ Q N` is a morphism that both
   `G` and `P` send to isomorphisms and the counit of `P ⊣ Q` at `N` is
   invertible, then `ρ_K` is an isomorphism. By step 1 and the invertible
   counit, `ρ_{Q N}` is an isomorphism; naturality of `ρ` (from naturality of
   `ε` and of `e⁻¹`) gives `G(u) ≫ ρ_{Q N} = ρ_K ≫ P(u)`, and the two-out-of-three
   property for isomorphisms concludes.
3. `isIso_restriction_of_distTriang`: if `X₁ ⟶ K ⟶ Q P K ⟶` is a distinguished
   triangle whose second arrow is the unit of `P ⊣ Q`, with `G X₁` and `P X₁`
   zero and the counit of `P ⊣ Q` invertible, then `ρ_K` is an isomorphism.
   The triangulated functors `G` and `P` send the triangle to distinguished
   triangles with zero first vertex, so their second arrows are isomorphisms
   (`Triangle.isZero₁_iff_isIso₂`); step 2 applies with `u` the unit at `K`.

For the concrete theorem `isIso_traitSectionsRestriction_of_isZero`:

- The closed point and the generic point have complementary images
  (`isCompl_endClosedPoint_puncturedEndToTrait`), so the package gives the
  open–closed triangle `Dj_! Lj^* K ⟶ K ⟶ Ri_* Li^* K ⟶`, whose second arrow is
  the unit of `Li^* ⊣ Ri_*` (`exists_distTriang_openClosed_derived`).
- `Li^*` kills `Dj_! Lj^* K` because the two images are disjoint
  (`isZero_leftDerivedUpperStar_obj_openImmersionLowerShriek_of_disjoint`), and
  `Rb_*` kills it by hypothesis.
- The counit of `Li^* ⊣ Ri_*` is invertible because `i` is a closed immersion
  (an instance of the package).
- Step 3 then gives the result. The hypotheses are first restated with the
  composite functor `Lj^* ⋙ Dj_!` appearing in the triangle, using
  `Functor.comp_obj`.

## Source

Fu, *A Thom–Sebastiani theorem in characteristic p* (2014), Lemma 4.1 and its
proof, printed pp. 112–113. Fu's proof starts from the triangle
`K' ⟶ K ⟶ j_! RΦ_η(K) ⟶`, whose first arrow is the Library's
`traitSpecializationMap`. The reduction in this module is standard category
theory and does not follow a particular text.
