import Langlands.Shimura.Coefficients.EtaleTorsorPullback

/-! # Finite geometric torsors on a pullback square

Let `Q` be an étale scheme over `X` with an action of a group `G`, and let a pullback square

```
W --w--> Q.V.left
|q          | Q.V.hom
Z --f-->    X
```

be given. Endomorphisms `σ g` of `W` over `Z` lying over the deck transformations of `Q`
form an action of `G` on the étale scheme `q : W ⟶ Z` (`pullbackSquareAction`). If `Q` is a
finite geometric `G`-torsor, so is this action (`pullbackSquareAction_isFiniteGeometricTorsor`).
Unlike `IsFiniteGeometricTorsor.pullback`, the square is arbitrary, not the chosen fibre
product. See `EtaleTorsorPullbackSquare.md`.
-/

noncomputable section

universe u

namespace Langlands.Shimura.Coefficients

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Z W : Scheme.{u}} {G : Type u} [Group G] (Q : Action X.Etale G)
  {f : Z ⟶ X} {w : W ⟶ Q.V.left} {q : W ⟶ Z}
  (hsq : IsPullback w q Q.V.hom f) (σ : G → (W ⟶ W))
  (hσq : ∀ g, σ g ≫ q = q) (hσw : ∀ g, σ g ≫ w = w ≫ (Q.ρ g).asHom.left)

include hsq in
/-- The base change `q` of the étale map `Q.V.hom` is étale. -/
theorem etale_of_isPullback_square : Etale q :=
  MorphismProperty.of_isPullback (P := @Etale) hsq Q.V.prop

/-- **The action on a pullback square.** The endomorphisms `σ g` of `W` over `Z` lying over
the deck transformations of `Q` form an action of `G` on the étale scheme `q : W ⟶ Z`. -/
def pullbackSquareAction : Action Z.Etale G :=
  haveI : Etale q := etale_of_isPullback_square Q hsq
  { V := Scheme.Etale.mk q
    ρ :=
      { toFun := fun g => End.of (MorphismProperty.Over.homMk (σ g) (hσq g))
        map_one' := by
          apply End.ext
          apply MorphismProperty.Over.Hom.ext
          change σ 1 = 𝟙 W
          apply hsq.hom_ext
          · rw [hσw, map_one, End.one_asHom, Category.id_comp]
            exact Category.comp_id w
          · rw [hσq, Category.id_comp]
        map_mul' := fun g g' => by
          apply End.ext
          apply MorphismProperty.Over.Hom.ext
          change σ (g * g') = σ g' ≫ σ g
          apply hsq.hom_ext
          · rw [hσw, Category.assoc, hσw, ← Category.assoc, hσw, Category.assoc, map_mul,
              End.mul_asHom]
            rfl
          · rw [hσq, Category.assoc, hσq, hσq] } }

@[simp] theorem pullbackSquareAction_V_left :
    (pullbackSquareAction Q hsq σ hσq hσw).V.left = W := rfl

@[simp] theorem pullbackSquareAction_V_hom :
    (pullbackSquareAction Q hsq σ hσq hσw).V.hom = q := rfl

@[simp] theorem pullbackSquareAction_ρ_left (g : G) :
    ((pullbackSquareAction Q hsq σ hσq hσw).ρ g).asHom.left = σ g := rfl

/-- **The action on a pullback square of a torsor is a torsor.** If `Q` is a finite
geometric `G`-torsor over `X`, then `pullbackSquareAction` is a finite geometric `G`-torsor
over `Z`. -/
theorem pullbackSquareAction_isFiniteGeometricTorsor (hQ : IsFiniteGeometricTorsor X Q) :
    IsFiniteGeometricTorsor Z (pullbackSquareAction Q hsq σ hσq hσw) := by
  have : IsFinite Q.V.hom := hQ.2.1
  have : Surjective Q.V.hom := ⟨hQ.2.2.1⟩
  have : IsFinite q := MorphismProperty.of_isPullback (P := @IsFinite) hsq inferInstance
  have : Surjective q :=
    MorphismProperty.of_isPullback (P := @Surjective) hsq inferInstance
  refine ⟨hQ.1, (inferInstance : IsFinite q), q.surjective, ?_⟩
  intro Ω _ _ a b hab
  change Spec (CommRingCat.of Ω) ⟶ W at a b
  change a ≫ q = b ≫ q at hab
  have hab' : (a ≫ w) ≫ Q.V.hom = (b ≫ w) ≫ Q.V.hom := by
    rw [Category.assoc, Category.assoc, hsq.w, ← Category.assoc, hab, Category.assoc]
  obtain ⟨g, hg, hu⟩ := hQ.2.2.2 Ω (a ≫ w) (b ≫ w) hab'
  have key : ∀ g' : G, a ≫ σ g' = b ↔ (a ≫ w) ≫ (Q.ρ g').asHom.left = b ≫ w := by
    intro g'
    refine ⟨fun h' => by rw [Category.assoc, ← hσw, ← Category.assoc, h'], fun h' => ?_⟩
    apply hsq.hom_ext
    · rw [Category.assoc, hσw, ← Category.assoc, h']
    · rw [Category.assoc, hσq, hab]
  exact ⟨g, (key g).mpr hg, fun g' hg' => hu g' ((key g').mp hg')⟩

end Langlands.Shimura.Coefficients
