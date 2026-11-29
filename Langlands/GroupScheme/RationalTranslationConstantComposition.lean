import Langlands.GroupScheme.RationalTranslationLaws
import Langlands.AlgebraicGeometry.RationalMapOpenRepresentative
import Langlands.GroupScheme.FieldSeparatedProof

/-! # Composing rational translations with a constant inner translate -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.GroupTranslationChart

open Langlands.AlgebraicGeometry
open Langlands.AlgebraicGeometry.DenseGroupMultiplication

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [Smooth G.X.hom] [ConnectedSpace G.X.left]
  {X : Over (Spec (CommRingCat.of k))} [IsIntegral X.left] [X.left.IsSeparated]
  (A : GroupTranslationChart G X)

/-- When the inner group element is a ground-field point, two defined
translations force the product translation to be defined, with the same
value. The parameter for the outer group element may vary on any nonempty
test scheme. -/
def ConstantTranslationCompositionStatement : Prop :=
  ∀ {T : Over (Spec (CommRingCat.of k))} [Nonempty T.left]
    (g : T ⟶ G.X) (h : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X) (x : T ⟶ X)
    (w₁ w₂ : T ⟶ A.domainOver A),
    w₁ ≫ A.domainInclusion A = lift (toUnit T ≫ h) x →
    w₂ ≫ A.domainInclusion A = lift g (w₁ ≫ A.actionHom A) →
    ∃ w₃ : T ⟶ A.domainOver A,
      w₃ ≫ A.domainInclusion A = lift (g * (toUnit T ≫ h)) x ∧
      w₃ ≫ A.actionHom A = w₂ ≫ A.actionHom A

set_option maxHeartbeats 3500000 in
theorem action_mul_const : ConstantTranslationCompositionStatement A := by
  intro T _ g h x w₁ w₂ hw₁ hw₂
  let P := G.X ⊗ X
  let D := A.domainOver A
  let i := A.domainInclusion A
  let a := A.actionHom A
  let ηh : X ⟶ P := lift (toUnit X ≫ h) (𝟙 X)
  let X₀ := pullback ηh i
  let j₀ : X₀ ⟶ X := pullback.fst ηh i
  let b₀ : X₀ ⟶ D := pullback.snd ηh i
  have h₀ : j₀ ≫ ηh = b₀ ≫ i := pullback.condition
  let P₀ := G.X ⊗ X₀
  let φ : P₀ ⟶ P := lift (fst G.X X₀) (snd G.X X₀ ≫ b₀ ≫ a)
  let F := pullback φ i
  let j₁ : F ⟶ P₀ := pullback.fst φ i
  let b₁ : F ⟶ D := pullback.snd φ i
  let e := GrpObj.mulRight h
  let u : F ⟶ P := j₁ ≫ (𝟙 G.X ⊗ₘ j₀) ≫ (e.hom ⊗ₘ 𝟙 X)
  let r₁ : F ⟶ D := j₁ ≫ snd G.X X₀ ≫ b₀
  let r₂ : F ⟶ D := b₁
  let g₀ : F ⟶ G.X := j₁ ≫ fst G.X X₀
  let x₀ : F ⟶ X := j₁ ≫ snd G.X X₀ ≫ j₀
  have hr₁ : r₁ ≫ i = lift (toUnit F ≫ h) x₀ := by
    simp only [r₁, Category.assoc, ← h₀, ηh, comp_lift, Category.comp_id,
      comp_toUnit_assoc, x₀]
  have hr₂ : r₂ ≫ i = lift g₀ (r₁ ≫ a) := by
    rw [show r₂ ≫ i = j₁ ≫ φ from pullback.condition.symm]
    simp only [φ, comp_lift, g₀, r₁, Category.assoc]
  have hu : u = lift (g₀ * (toUnit F ≫ h)) x₀ := by
    have ht : e.hom = (𝟙 G.X) * (toUnit G.X ≫ h) := rfl
    apply CartesianMonoidalCategory.hom_ext
    · simp only [u, Category.assoc, tensorHom_fst, Category.comp_id, ht,
        MonObj.comp_mul, comp_toUnit_assoc, lift_fst, g₀]
    · simp only [u, Category.assoc, tensorHom_snd, Category.comp_id, x₀, lift_snd]
  let τ₀ : T ⟶ X₀ := pullback.lift x w₁ (by
    change x ≫ ηh = w₁ ≫ i
    rw [hw₁]
    simp [ηh])
  have hτ₁ : τ₀ ≫ j₀ = x := pullback.lift_fst _ _ _
  have hτ₂ : τ₀ ≫ b₀ = w₁ := pullback.lift_snd _ _ _
  let t₀ : T ⟶ P₀ := lift g τ₀
  have ht₀ : t₀ ≫ φ = w₂ ≫ i := by
    rw [hw₂]
    simp only [t₀, φ, comp_lift, lift_fst, lift_snd_assoc, reassoc_of% hτ₂]
    rfl
  let t := pullback.lift t₀ w₂ ht₀
  have ht₁ : t ≫ j₁ = t₀ := pullback.lift_fst _ _ _
  have htb : t ≫ b₁ = w₂ := pullback.lift_snd _ _ _
  have htu : t ≫ u = lift (g * (toUnit T ≫ h)) x := by
    rw [hu, comp_lift, MonObj.comp_mul, comp_toUnit_assoc]
    simp only [g₀, x₀, ← Category.assoc t, ht₁, t₀, lift_fst, lift_snd_assoc,
      hτ₁]
  have : Nonempty F.left := ⟨t.left (Classical.choice ‹Nonempty T.left›)⟩
  have hi : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion (A.domainInclusion A).left)
  have hj₀ : IsOpenImmersion j₀.left := MorphismProperty.of_isPullback
    ((IsPullback.of_hasPullback ηh i).map (Over.forget _)).flip hi
  have hj₁ : IsOpenImmersion j₁.left := MorphismProperty.of_isPullback
    ((IsPullback.of_hasPullback φ i).map (Over.forget _)).flip hi
  have : IsOpenImmersion (𝟙 G.X ⊗ₘ j₀).left := isOpenImmersion_tensorHom _ _
  have : IsIso (e.hom ⊗ₘ 𝟙 X).left := (Over.forget _).map_isIso (e.hom ⊗ₘ 𝟙 X)
  have : IsOpenImmersion u.left := by
    simp only [u, Over.comp_left]
    infer_instance
  have : IsIntegral P.left := modelProduct_integral G X
  have : IsIntegral F.left := isIntegral_of_isOpenImmersion u.left
  have : IsDominant u.left := ⟨u.left.isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  let b := b₁ ≫ a
  let p := partialMapOfOpenImmersion u.left b.left
  let m := A.maximalTranslation A
  have : Nonempty D.left := m.dense_domain.nonempty.to_subtype
  let s := fromGenericTest F
  obtain ⟨v₃, hv₃⟩ := exists_genericLift i u
  have hv₁ : (s ≫ r₁) ≫ i = lift (toUnit (genericTest F) ≫ h) (s ≫ x₀) := by
    simp only [Category.assoc, hr₁, comp_lift, comp_toUnit_assoc]
  have hv₂ : (s ≫ r₂) ≫ i = lift (s ≫ g₀) ((s ≫ r₁) ≫ a) := by
    simp only [Category.assoc, hr₂, comp_lift]
  have hv₃' : v₃ ≫ i = lift ((s ≫ g₀) * (toUnit (genericTest F) ≫ h)) (s ≫ x₀) := by
    rw [hv₃, hu, comp_lift, MonObj.comp_mul, comp_toUnit_assoc]
  have he := action_mul_of_defined A A A (s ≫ g₀) (toUnit _ ≫ h) (s ≫ x₀)
    (s ≫ r₁) (s ≫ r₂) v₃ hv₁ hv₂ hv₃'
  let v₀ := s.left ≫ u.left.isoOpensRange.hom
  have hv₀ : v₀ ≫ p.domain.ι = s.left ≫ u.left := by
    change (s.left ≫ u.left.isoOpensRange.hom) ≫ u.left.opensRange.ι = _
    rw [Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]
  have hd : v₀ ≫ p.domain.ι = v₃.left ≫ m.domain.ι :=
    hv₀.trans (congrArg Over.Hom.left hv₃).symm
  have : IsDominant (v₀ ≫ p.domain.ι) := hv₀.symm ▸ inferInstance
  have ha : v₀ ≫ p.hom = v₃.left ≫ m.hom := by
    change (s.left ≫ u.left.isoOpensRange.hom) ≫ p.hom = _
    rw [Category.assoc, partialMapOfOpenImmersion_fac]
    change (s ≫ b₁ ≫ a).left = (v₃ ≫ a).left
    simpa only [Category.assoc] using congrArg Over.Hom.left he
  have hr : p.toRationalMap = (A.translation A).toRationalMap :=
    (rationalMap_eq_of_common_dominant_test p m v₀ v₃.left hd ha).trans
      (A.translation A).toRationalMap.toRationalMap_toPartialMap
  obtain ⟨v, hv, hva⟩ := exists_lift_maximal_domain_of_open
    (A.translation A).toRationalMap u.left b.left hr
  let v' : F ⟶ D := Over.homMk v (by
    change v ≫ (A.translation A).toRationalMap.domain.ι ≫ P.hom = F.hom
    rw [← Category.assoc, hv, Over.w])
  have hv' : v' ≫ i = u := Over.OverMorphism.ext hv
  have hva' : v' ≫ a = b := Over.OverMorphism.ext hva
  refine ⟨t ≫ v', ?_, ?_⟩
  · rw [Category.assoc, hv', htu]
  · rw [Category.assoc, hva']
    change t ≫ b₁ ≫ a = _
    rw [← Category.assoc, htb]

set_option maxHeartbeats 1500000 in
/-- A rational point whose translation is the identity on a nonempty open
is the group unit. -/
theorem action_faithful (g : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X) (V : X.left.Opens)
    (hV : (V : Set X.left).Nonempty) (w : Langlands.AlgebraicGeometry.AlgebraicSpace.ProperSchemeCover.openOver X V ⟶ A.domainOver A)
    (hw : w ≫ A.domainInclusion A = lift (toUnit _ ≫ g) (Langlands.AlgebraicGeometry.AlgebraicSpace.ProperSchemeCover.openOverι X V))
    (ha : w ≫ A.actionHom A = Langlands.AlgebraicGeometry.AlgebraicSpace.ProperSchemeCover.openOverι X V) :
    g = 1 := by
  have : IsIntegral A.U.left := isIntegral_of_isOpenImmersion A.toModel.left
  have : Nonempty (Langlands.AlgebraicGeometry.AlgebraicSpace.ProperSchemeCover.openOver X V).left := hV.to_subtype
  have : IsDominant A.toModel.left := toModel_dominant A
  have : IsDominant A.toGroup.left := toGroup_dominant A
  have : GeometricallyConnected G.X.hom := group_geometricallyConnected G
  have : IsIntegral G.X.left := isIntegral_of_smooth_geometricallyConnected G.X.hom
  let t := fromGenericTest A.U
  let e : G.X ≅ G.X :=
    { hom := (toUnit G.X ≫ g) * 𝟙 G.X
      inv := (toUnit G.X ≫ g⁻¹) * 𝟙 G.X
      hom_inv_id := by simp [MonObj.comp_mul, GrpObj.comp_inv]
      inv_hom_id := by simp [MonObj.comp_mul, GrpObj.comp_inv] }
  let f := A.toGroup ≫ e.hom
  have : IsIso e.hom.left := ((Over.forget _).mapIso e).isIso_hom
  have : IsDominant f.left := by rw [show f.left = A.toGroup.left ≫ e.hom.left from rfl]; infer_instance
  obtain ⟨v, hv⟩ := exists_genericLift (Langlands.AlgebraicGeometry.AlgebraicSpace.ProperSchemeCover.openOverι X V) A.toModel
  obtain ⟨b, hb⟩ := exists_genericLift A.toGroup f
  have hb' : (toUnit (genericTest A.U) ≫ g) * (t ≫ A.toGroup) = b ≫ A.toGroup := by
    rw [hb]
    change _ = t ≫ A.toGroup ≫ ((toUnit G.X ≫ g) * (𝟙 G.X))
    simp [MonObj.comp_mul]
  obtain ⟨u, hu, hua⟩ := exists_lift_chart_product A A (toUnit _ ≫ g) t b hb'
  have he : v ≫ w = u := by
    apply (cancel_mono (A.domainInclusion A)).mp
    simp only [Category.assoc, hw, hu, comp_lift, comp_toUnit_assoc, hv]
    rfl
  have hbm : b ≫ A.toModel = t ≫ A.toModel := by
    rw [← hua, ← he, Category.assoc, ha, hv]
  have : Mono A.toModel := Over.mono_of_mono_left _
  have hbt : b = t := (cancel_mono A.toModel).mp hbm
  have hge : toUnit (genericTest A.U) ≫ g = 1 := by
    rw [hbt] at hb'
    exact mul_right_cancel (hb'.trans (one_mul _).symm)
  have : IsSeparated G.X.hom := fieldSeparated k G
  have hsur : Function.Surjective (toUnit (genericTest A.U)).left :=
    fun y ↦ ⟨IsLocalRing.closedPoint A.U.left.functionField,
      Subsingleton.elim (α := PrimeSpectrum k) _ y⟩
  have : IsDominant (toUnit (genericTest A.U)).left := ⟨hsur.denseRange⟩
  have : IsReduced (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of k)))
  apply Over.OverMorphism.ext
  apply AlgebraicGeometry.ext_of_isDominant_of_isSeparated G.X.hom
    ((Over.w g).trans (Over.w (1 : 𝟙_ _ ⟶ G.X)).symm) (toUnit (genericTest A.U)).left
  simpa only [← Over.comp_left, MonObj.comp_one] using congrArg Over.Hom.left hge

end Langlands.GroupScheme.GroupTranslationChart
