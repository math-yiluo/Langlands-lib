import Langlands.AlgebraicGeometry.DenseGroupMultiplication
import Langlands.AlgebraicGeometry.PointedConnectedComponentGeometry
import Langlands.AlgebraicGeometry.SmoothNormalDomainStalks
import Langlands.GroupScheme.RelativeIdentityComponent.BaseChange
import Mathlib.AlgebraicGeometry.Birational.RationalMap

/-! # Rational translations between models of a group -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

open Langlands.AlgebraicGeometry

/-- An open chart identifies nonempty opens of a group and its model. -/
structure GroupTranslationChart {S : Scheme.{u}} (G : GroupScheme S) (X : Over S) where
  U : Over S
  toGroup : U ⟶ G.X
  toModel : U ⟶ X
  [group_open : IsOpenImmersion toGroup.left]
  [model_open : IsOpenImmersion toModel.left]
  [nonempty : Nonempty U.left]

attribute [instance] GroupTranslationChart.group_open GroupTranslationChart.model_open
  GroupTranslationChart.nonempty

namespace GroupTranslationChart

open DenseGroupMultiplication
open RelativeIdentityComponent (range_of_isPullback)

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k]
variable (G : GroupScheme (Spec (CommRingCat.of k))) [Smooth G.X.hom] [ConnectedSpace G.X.left]

omit [Smooth G.X.hom] in
theorem group_geometricallyConnected : GeometricallyConnected G.X.hom := by
  let e : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X := 1
  exact geometricallyConnected_of_connected_section G.X.hom e.left (Over.w e)

theorem modelProduct_integral (X : Over (Spec (CommRingCat.of k))) [IsIntegral X.left] :
    IsIntegral (G.X ⊗ X).left := by
  have : GeometricallyConnected G.X.hom := group_geometricallyConnected G
  exact isIntegral_of_smooth_geometricallyConnected (pullback.snd G.X.hom X.hom)

variable {G} {X Y : Over (Spec (CommRingCat.of k))} [IsIntegral X.left] [IsIntegral Y.left]
  (A : GroupTranslationChart G X) (B : GroupTranslationChart G Y)

omit [Smooth G.X.hom] [ConnectedSpace G.X.left] in
theorem toModel_dominant : IsDominant A.toModel.left :=
  ⟨A.toModel.left.isOpenMap.isOpen_range.dense
    ⟨_, Classical.choice A.nonempty, rfl⟩⟩

omit [IsIntegral X.left] in
theorem toGroup_dominant : IsDominant A.toGroup.left := by
  have : GeometricallyConnected G.X.hom := group_geometricallyConnected G
  have : IsIntegral G.X.left := isIntegral_of_smooth_geometricallyConnected G.X.hom
  exact ⟨A.toGroup.left.isOpenMap.isOpen_range.dense
    ⟨_, Classical.choice A.nonempty, rfl⟩⟩

private def chartMul : G.X ⊗ A.U ⟶ G.X :=
  fst G.X A.U * (snd G.X A.U ≫ A.toGroup)

private def chartDomain : Over (Spec (CommRingCat.of k)) := pullback (chartMul A) B.toGroup

private def chartInclusion : chartDomain A B ⟶ G.X ⊗ X :=
  pullback.fst (chartMul A) B.toGroup ≫ (𝟙 G.X ⊗ₘ A.toModel)

private def chartHom : chartDomain A B ⟶ Y :=
  pullback.snd (chartMul A) B.toGroup ≫ B.toModel

omit [Smooth G.X.hom] [ConnectedSpace G.X.left] [IsIntegral X.left] [IsIntegral Y.left] in
private theorem isPullback_chartDomain :
    IsPullback (pullback.fst (chartMul A) B.toGroup).left
      (pullback.snd (chartMul A) B.toGroup).left (chartMul A).left B.toGroup.left :=
  (IsPullback.of_hasPullback (chartMul A) B.toGroup).map (Over.forget (Spec (CommRingCat.of k)))

private instance : IsOpenImmersion (chartInclusion A B).left := by
  have : IsOpenImmersion (pullback.fst (chartMul A) B.toGroup).left :=
    MorphismProperty.of_isPullback (isPullback_chartDomain A B).flip inferInstance
  have : IsOpenImmersion (𝟙 G.X ⊗ₘ A.toModel).left :=
    isOpenImmersion_tensorHom (𝟙 G.X) A.toModel
  unfold chartInclusion
  rw [Over.comp_left]
  infer_instance

omit [IsIntegral X.left] in
private theorem chartMul_dominant : IsDominant (chartMul A).left := by
  let s : A.U ⟶ G.X ⊗ A.U := lift 1 (𝟙 _)
  have he : s ≫ chartMul A = A.toGroup := by
    simp [s, chartMul, MonObj.comp_mul]
  have : IsDominant (s.left ≫ (chartMul A).left) := by
    rw [← Over.comp_left, he]
    exact toGroup_dominant A
  exact IsDominant.of_comp s.left _

omit [IsIntegral X.left] [IsIntegral Y.left] in
private theorem chartDomain_nonempty : Nonempty (chartDomain A B).left := by
  have : IsDominant (chartMul A).left := chartMul_dominant A
  have hopen := B.toGroup.left.isOpenMap.isOpen_range
  have hne : (Set.range B.toGroup.left).Nonempty :=
    Set.range_nonempty _
  obtain ⟨z, hz, v, rfl⟩ := (chartMul A).left.denseRange.inter_open_nonempty _ hopen hne
  have hr := range_of_isPullback (isPullback_chartDomain A B)
  have hv : v ∈ Set.range (pullback.fst (chartMul A) B.toGroup).left := by
    rw [hr]
    exact hz
  exact ⟨hv.choose⟩

omit [IsIntegral Y.left] in
private theorem chartInclusion_dominant : IsDominant (chartInclusion A B).left := by
  have : IsIntegral (G.X ⊗ X).left := modelProduct_integral G X
  let : Nonempty (chartDomain A B).left := chartDomain_nonempty A B
  exact ⟨(chartInclusion A B).left.isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩

private theorem chartHom_dominant : IsDominant (chartHom A B).left := by
  have : IsIntegral A.U.left := isIntegral_of_isOpenImmersion A.toModel.left
  have : IsIntegral (G.X ⊗ A.U).left := modelProduct_integral G A.U
  have : Nonempty (pullback (chartMul A) B.toGroup).left := chartDomain_nonempty A B
  let p := pullback.fst (chartMul A) B.toGroup
  let q := pullback.snd (chartMul A) B.toGroup
  have hp : IsOpenImmersion p.left :=
    MorphismProperty.of_isPullback (isPullback_chartDomain A B).flip inferInstance
  have : IsDominant p.left :=
    ⟨p.left.isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  have : IsDominant (chartMul A).left := chartMul_dominant A
  have : IsDominant (q.left ≫ B.toGroup.left) := by
    rw [← Over.comp_left, ← pullback.condition, Over.comp_left]
    infer_instance
  have : IsDominant q.left := IsDominant.of_comp_of_isOpenImmersion q.left B.toGroup.left
  have : IsDominant B.toModel.left := toModel_dominant B
  change IsDominant (q.left ≫ B.toModel.left)
  infer_instance

/-- Multiplication from the source model's chart, with output in the target
model's chart. -/
def translation : (G.X ⊗ X).left.PartialMap Y.left :=
  let i := (chartInclusion A B).left
  have : IsDominant i := chartInclusion_dominant A B
  ⟨i.opensRange, i.denseRange, i.isoOpensRange.inv ≫ (chartHom A B).left⟩

omit [IsIntegral Y.left] in
theorem translation_over :
    (A.translation B).hom ≫ Y.hom = (A.translation B).domain.ι ≫ (G.X ⊗ X).hom := by
  change ((chartInclusion A B).left.isoOpensRange.inv ≫ (chartHom A B).left) ≫ Y.hom = _
  rw [Category.assoc, Over.w, ← Over.w (chartInclusion A B), ← Category.assoc,
    Scheme.Hom.isoOpensRange_inv_comp]
  rfl

/-- Translation on the largest open on which its formula extends. -/
def maximalTranslation [Y.left.IsSeparated] : (G.X ⊗ X).left.PartialMap Y.left :=
  have : IsIntegral (G.X ⊗ X).left := modelProduct_integral G X
  (A.translation B).toRationalMap.toPartialMap

omit [IsIntegral Y.left] in
theorem maximalTranslation_over [Y.left.IsSeparated] :
    (A.maximalTranslation B).hom ≫ Y.hom =
      (A.maximalTranslation B).domain.ι ≫ (G.X ⊗ X).hom := by
  have : IsIntegral (G.X ⊗ X).left := modelProduct_integral G X
  let r := A.translation B
  let : (G.X ⊗ X).left.Over (Spec (CommRingCat.of k)) := ⟨(G.X ⊗ X).hom⟩
  let : Y.left.Over (Spec (CommRingCat.of k)) := ⟨Y.hom⟩
  have : r.IsOver (Spec (CommRingCat.of k)) := Scheme.PartialMap.isOver_iff.mpr (translation_over A B)
  have : r.toRationalMap.toPartialMap.IsOver (Spec (CommRingCat.of k)) := inferInstance
  exact Scheme.PartialMap.isOver_iff.mp this

/-- The domain of translation as a scheme over the ground field. -/
def domainOver [Y.left.IsSeparated] : Over (Spec (CommRingCat.of k)) :=
  Over.mk ((A.maximalTranslation B).domain.ι ≫ (G.X ⊗ X).hom)

/-- The inclusion of the maximal domain in the product. -/
def domainInclusion [Y.left.IsSeparated] : A.domainOver B ⟶ G.X ⊗ X :=
  Over.homMk (A.maximalTranslation B).domain.ι rfl

/-- The morphism on the maximal domain, over the ground field. -/
def actionHom [Y.left.IsSeparated] : A.domainOver B ⟶ Y :=
  Over.homMk (A.maximalTranslation B).hom (A.maximalTranslation_over B)

instance [Y.left.IsSeparated] : IsOpenImmersion (A.domainInclusion B).left :=
  inferInstanceAs (IsOpenImmersion (A.maximalTranslation B).domain.ι)

instance [Y.left.IsSeparated] : Mono (A.domainInclusion B) :=
  Over.mono_of_mono_left _

theorem maximalTranslation_dominant [Y.left.IsSeparated] :
    IsDominant (A.actionHom B).left := by
  have : IsIntegral (G.X ⊗ X).left := modelProduct_integral G X
  let i := (chartInclusion A B).left
  let r := A.translation B
  let j := (G.X ⊗ X).left.homOfLE r.le_domain_toRationalMap
  have hj : j ≫ (A.actionHom B).left = r.hom := r.toPartialMap_toRationalMap_restrict
  have : IsDominant (chartHom A B).left := chartHom_dominant A B
  have : IsDominant (j ≫ (A.actionHom B).left) := by
    rw [hj]
    exact inferInstanceAs (IsDominant (i.isoOpensRange.inv ≫ (chartHom A B).left))
  exact IsDominant.of_comp j _

set_option maxHeartbeats 1000000 in
omit [IsIntegral Y.left] in
/-- The maximal translation agrees with multiplication whenever the input and
the product lift to the specified charts. -/
theorem exists_lift_chart_product [Y.left.IsSeparated] {T : Over (Spec (CommRingCat.of k))}
    (g : T ⟶ G.X) (x : T ⟶ A.U) (y : T ⟶ B.U)
    (h : g * (x ≫ A.toGroup) = y ≫ B.toGroup) :
    ∃ w : T ⟶ A.domainOver B, w ≫ A.domainInclusion B = lift g (x ≫ A.toModel) ∧
      w ≫ A.actionHom B = y ≫ B.toModel := by
  have : IsIntegral (G.X ⊗ X).left := modelProduct_integral G X
  let φ := lift g x
  have hφ : φ ≫ chartMul A = y ≫ B.toGroup := by
    simpa [φ, chartMul, MonObj.comp_mul] using h
  let v := pullback.lift φ y hφ
  have vi : v ≫ chartInclusion A B = lift g (x ≫ A.toModel) := by
    simp [v, chartInclusion, φ]
  have va : v ≫ chartHom A B = y ≫ B.toModel := by simp [v, chartHom]
  let r := A.translation B
  let i := (chartInclusion A B).left
  let j := (G.X ⊗ X).left.homOfLE r.le_domain_toRationalMap
  have hj : j ≫ (A.actionHom B).left = r.hom := r.toPartialMap_toRationalMap_restrict
  let w₀ := v.left ≫ i.isoOpensRange.hom ≫ j
  have hw : w₀ ≫ (A.domainInclusion B).left = (lift g (x ≫ A.toModel)).left := by
    change w₀ ≫ (A.maximalTranslation B).domain.ι = _
    rw [show (A.maximalTranslation B).domain.ι = r.toRationalMap.domain.ι from rfl]
    simp only [w₀, Category.assoc, j, Scheme.homOfLE_ι, r, translation]
    change v.left ≫ i.isoOpensRange.hom ≫ i.opensRange.ι = _
    rw [Scheme.Hom.isoOpensRange_hom_ι]
    exact congrArg Over.Hom.left vi
  have hw' : w₀ ≫ (A.domainOver B).hom = T.hom := by
    change w₀ ≫ (A.domainInclusion B).left ≫ (G.X ⊗ X).hom = _
    rw [← Category.assoc, hw, Over.w]
  refine ⟨Over.homMk w₀ hw', Over.OverMorphism.ext hw, Over.OverMorphism.ext ?_⟩
  change w₀ ≫ (A.actionHom B).left = _
  simp only [w₀, Category.assoc, hj, r, translation]
  change v.left ≫ i.isoOpensRange.hom ≫ i.isoOpensRange.inv ≫ (chartHom A B).left = _
  rw [Iso.hom_inv_id_assoc]
  exact congrArg Over.Hom.left va

end GroupTranslationChart

end Langlands.GroupScheme
