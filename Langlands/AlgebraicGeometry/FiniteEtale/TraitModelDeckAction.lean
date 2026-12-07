import Langlands.AlgebraicGeometry.FiniteEtale.DenseTorsor
import Langlands.AlgebraicGeometry.SmoothReducedBase

/-! # Deck actions on finite étale models over a discrete valuation ring

Let `𝒳` be smooth over a discrete valuation ring `O` with generic fibre `X`, and let `𝒴` be
a finite étale cover of `𝒳` whose restriction to `X` is the cover underlying an action `P` of
a group `G` on the small étale site of `X`. Endomorphisms `φ g` of `𝒴` over `𝒳` that restrict
to the deck transformations of `P` on the generic fibre are unique, so they form an action of
`G` on `𝒴` (`modelDeckAction`). If `P` is a finite geometric torsor, so is this action
(`modelDeckAction_isFiniteGeometricTorsor`). See `TraitModelDeckAction.md`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Shimura.Coefficients

noncomputable section

namespace Langlands.AlgebraicGeometry.FiniteEtale

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {O K : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K]
  {X 𝒳 : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of K)}
  {f : 𝒳 ⟶ Spec (CommRingCat.of O)} {j : X ⟶ 𝒳}
  {G : Type u} [Group G] (P : Action X.Etale G) (𝒴 : Cover 𝒳)
  {jY : P.V.left ⟶ 𝒴.obj.left}

omit [IsDiscreteValuationRing O] in
/-- Two endomorphisms of a finite étale cover of a smooth model over a discrete valuation
ring, over the base, are equal when they agree on the generic fibre. -/
theorem modelCover_hom_ext [Smooth f]
    (h : IsPullback j p f (Spec.map (CommRingCat.ofHom (algebraMap O K))))
    (hY : IsPullback jY P.V.hom 𝒴.obj.hom j) {a b : 𝒴.obj.left ⟶ 𝒴.obj.left}
    (ha : a ≫ 𝒴.obj.hom = 𝒴.obj.hom) (hb : b ≫ 𝒴.obj.hom = 𝒴.obj.hom)
    (hab : jY ≫ a = jY ≫ b) : a = b := by
  have : IsReduced 𝒴.obj.left :=
    SmoothReducedBase.isReduced_of_smooth_over_spec (CommRingCat.of O) 𝒴.obj.left
      (𝒴.obj.hom ≫ f)
  have hdense : Dense (Set.range jY) :=
    TraitModel.dense_range_of_isPullback (hY.paste_vert h)
  have : IsDominant jY := ⟨hdense⟩
  exact ext_of_isDominant_of_isSeparated 𝒴.obj.hom (ha.trans hb.symm) jY hab

variable (φ : G → (𝒴.obj.left ⟶ 𝒴.obj.left))

omit [IsDiscreteValuationRing O] in
/-- The model endomorphisms that restrict to the deck transformations compose like the
group. -/
theorem modelDeck_mul [Smooth f]
    (h : IsPullback j p f (Spec.map (CommRingCat.ofHom (algebraMap O K))))
    (hY : IsPullback jY P.V.hom 𝒴.obj.hom j)
    (hφ : ∀ g, φ g ≫ 𝒴.obj.hom = 𝒴.obj.hom)
    (hjφ : ∀ g, jY ≫ φ g = (P.ρ g).asHom.left ≫ jY) (g g' : G) :
    φ (g * g') = φ g' ≫ φ g := by
  refine modelCover_hom_ext P 𝒴 h hY (hφ _) (by rw [Category.assoc, hφ, hφ]) ?_
  rw [hjφ, ← Category.assoc, hjφ, Category.assoc, hjφ, ← Category.assoc, map_mul,
    End.mul_asHom]
  rfl

omit [IsDiscreteValuationRing O] in
/-- The model endomorphism attached to the identity is the identity. -/
theorem modelDeck_one [Smooth f]
    (h : IsPullback j p f (Spec.map (CommRingCat.ofHom (algebraMap O K))))
    (hY : IsPullback jY P.V.hom 𝒴.obj.hom j)
    (hφ : ∀ g, φ g ≫ 𝒴.obj.hom = 𝒴.obj.hom)
    (hjφ : ∀ g, jY ≫ φ g = (P.ρ g).asHom.left ≫ jY) :
    φ 1 = 𝟙 _ := by
  refine modelCover_hom_ext P 𝒴 h hY (hφ _) (Category.id_comp _) ?_
  rw [hjφ, map_one, End.one_asHom, Category.comp_id]
  rfl

/-- **The deck action on the model.** The endomorphisms `φ g` of `𝒴` over `𝒳` that restrict
to the deck transformations of `P` on the generic fibre form an action of `G` on the cover
`𝒴`. -/
def modelDeckAction [Smooth f]
    (h : IsPullback j p f (Spec.map (CommRingCat.ofHom (algebraMap O K))))
    (hY : IsPullback jY P.V.hom 𝒴.obj.hom j)
    (hφ : ∀ g, φ g ≫ 𝒴.obj.hom = 𝒴.obj.hom)
    (hjφ : ∀ g, jY ≫ φ g = (P.ρ g).asHom.left ≫ jY) : Action (Cover 𝒳) G where
  V := 𝒴
  ρ :=
    { toFun := fun g => End.of (ObjectProperty.homMk (Over.homMk (φ g) (hφ g)))
      map_one' := by
        apply End.ext
        apply ObjectProperty.hom_ext
        apply Over.OverMorphism.ext
        exact modelDeck_one P 𝒴 φ h hY hφ hjφ
      map_mul' := fun g g' => by
        apply End.ext
        apply ObjectProperty.hom_ext
        apply Over.OverMorphism.ext
        exact modelDeck_mul P 𝒴 φ h hY hφ hjφ g g' }

omit [IsDiscreteValuationRing O] in
@[simp] theorem modelDeckAction_V [Smooth f]
    (h : IsPullback j p f (Spec.map (CommRingCat.ofHom (algebraMap O K))))
    (hY : IsPullback jY P.V.hom 𝒴.obj.hom j)
    (hφ : ∀ g, φ g ≫ 𝒴.obj.hom = 𝒴.obj.hom)
    (hjφ : ∀ g, jY ≫ φ g = (P.ρ g).asHom.left ≫ jY) :
    (modelDeckAction P 𝒴 φ h hY hφ hjφ).V = 𝒴 := rfl

omit [IsDiscreteValuationRing O] in
@[simp] theorem modelDeckAction_ρ_left [Smooth f]
    (h : IsPullback j p f (Spec.map (CommRingCat.ofHom (algebraMap O K))))
    (hY : IsPullback jY P.V.hom 𝒴.obj.hom j)
    (hφ : ∀ g, φ g ≫ 𝒴.obj.hom = 𝒴.obj.hom)
    (hjφ : ∀ g, jY ≫ φ g = (P.ρ g).asHom.left ≫ jY) (g : G) :
    ((modelDeckAction P 𝒴 φ h hY hφ hjφ).ρ g).asHom.hom.left = φ g := rfl

/-- **The model deck action is a torsor.** If `P` is a finite geometric `G`-torsor over the
generic fibre, then the deck action on the finite étale model `𝒴` is a finite geometric
`G`-torsor over `𝒳`. -/
theorem modelDeckAction_isFiniteGeometricTorsor [Smooth f]
    (h : IsPullback j p f (Spec.map (CommRingCat.ofHom (algebraMap O K))))
    (hY : IsPullback jY P.V.hom 𝒴.obj.hom j)
    (hφ : ∀ g, φ g ≫ 𝒴.obj.hom = 𝒴.obj.hom)
    (hjφ : ∀ g, jY ≫ φ g = (P.ρ g).asHom.left ≫ jY)
    (hP : IsFiniteGeometricTorsor X P) :
    IsFiniteGeometricTorsor 𝒳
      (((coverToEtale 𝒳).mapAction G).obj (modelDeckAction P 𝒴 φ h hY hφ hjφ)) := by
  have : Finite G := hP.1
  have : IsOpenImmersion j := isOpenImmersion_of_isPullback_trait f h
  have : IsOpenImmersion jY := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hY.flip
    inferInstance
  refine isFiniteGeometricTorsor_of_smooth_generic f h _ ?_ ?_
  · rintro _ ⟨x, rfl⟩
    obtain ⟨w, hw⟩ := hP.2.2.1 x
    refine ⟨jY w, ?_⟩
    change (jY ≫ 𝒴.obj.hom) w = j x
    rw [hY.w, Scheme.Hom.comp_apply]
    exact congrArg j hw
  · intro Ω _ _ a b hab hpt
    change Spec (CommRingCat.of Ω) ⟶ 𝒴.obj.left at a b
    change a ≫ 𝒴.obj.hom = b ≫ 𝒴.obj.hom at hab
    have hrange : Set.range (a ≫ 𝒴.obj.hom) ⊆ Set.range j := by
      rintro _ ⟨q, rfl⟩
      rw [Subsingleton.elim q (IsLocalRing.closedPoint Ω)]
      exact hpt
    let t : Spec (CommRingCat.of Ω) ⟶ X := IsOpenImmersion.lift j _ hrange
    have ht : t ≫ j = a ≫ 𝒴.obj.hom := IsOpenImmersion.lift_fac _ _ _
    let a' : Spec (CommRingCat.of Ω) ⟶ P.V.left := hY.lift a t ht.symm
    let b' : Spec (CommRingCat.of Ω) ⟶ P.V.left := hY.lift b t (ht.trans hab).symm
    have ha' : a' ≫ jY = a := hY.lift_fst _ _ _
    have hb' : b' ≫ jY = b := hY.lift_fst _ _ _
    have hsnd : a' ≫ P.V.hom = b' ≫ P.V.hom := by
      rw [hY.lift_snd, hY.lift_snd]
    obtain ⟨g, hg, hu⟩ := hP.2.2.2 Ω a' b' hsnd
    have key : ∀ g' : G, a ≫ φ g' = b ↔ a' ≫ (P.ρ g').asHom.left = b' := by
      intro g'
      rw [← ha', ← hb', Category.assoc, hjφ, ← Category.assoc]
      exact ⟨fun h' => (cancel_mono jY).mp h', fun h' => by rw [h']⟩
    exact ⟨g, (key g).mpr hg, fun g' hg' => hu g' ((key g').mp hg')⟩

end Langlands.AlgebraicGeometry.FiniteEtale
