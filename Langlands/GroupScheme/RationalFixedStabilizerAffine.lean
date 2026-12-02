import Langlands.GroupScheme.RationalTranslationStabilizer
import Langlands.GroupScheme.FixedPointActionAffineness

/-! # Affineness of a subgroup fixing a point of a rational translation -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.GroupTranslationChart

open Langlands.GroupScheme.FiniteEtaleImage (liftOver liftOver_fac)

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] [IsAlgClosed k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [Smooth G.X.hom] [ConnectedSpace G.X.left]
  {X : Over (Spec (CommRingCat.of k))} [IsIntegral X.left] [X.left.IsSeparated]
  (B : GroupTranslationChart G X)

/-- For a model locally of finite type, a smooth connected closed
subgroup with a universal fixed lift at a rational point of the model
is affine. -/
def RationalFixedStabilizerAffineStatement {k : Type u} [Field k] [IsAlgClosed k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [Smooth G.X.hom] [ConnectedSpace G.X.left]
    {X : Over (Spec (CommRingCat.of k))} [IsIntegral X.left] [X.left.IsSeparated]
    (B : GroupTranslationChart G X) [LocallyOfFiniteType X.hom] : Prop :=
  ∀ (H : GroupScheme (Spec (CommRingCat.of k))) [Smooth H.X.hom] [ConnectedSpace H.X.left]
    (i : H ⟶ G) (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)
    (b : H.X ⟶ B.domainOver B),
    IsClosedSubgroup i →
    b ≫ B.domainInclusion B = lift i.hom.hom (toUnit H.X ≫ x) →
    b ≫ B.actionHom B = toUnit H.X ≫ x →
    IsAffineHom H.X.hom

set_option maxHeartbeats 3000000 in
theorem isAffineHom_of_fixedTranslation [LocallyOfFiniteType X.hom] :
    RationalFixedStabilizerAffineStatement B := by
  intro H _ _ i x b hi hb hba
  have : IsClosedImmersion i.hom.hom.left := hi
  have : QuasiCompact H.X.hom := quasiCompact_of_smooth_connected H
  have : IsSeparated X.hom :=
    IsSeparated.of_comp X.hom (Limits.terminal.from (Spec (CommRingCat.of k)))
  let P := H.X ⊗ X
  let q : P ⟶ G.X ⊗ X := i.hom.hom ⊗ₘ 𝟙 X
  let D := q.left ⁻¹ᵁ (B.maximalTranslation B).domain
  let T := Langlands.AlgebraicGeometry.AlgebraicSpace.ProperSchemeCover.openOver P D
  let j := Langlands.AlgebraicGeometry.AlgebraicSpace.ProperSchemeCover.openOverι P D
  let e := liftOver (B.domainInclusion B) (j ≫ q) (by
    rintro _ ⟨y, rfl⟩
    change q.left (D.ι y) ∈ Set.range (B.maximalTranslation B).domain.ι
    rw [Scheme.Opens.range_ι]
    exact y.property)
  have he : e ≫ B.domainInclusion B = j ≫ q := liftOver_fac _ _ _
  let a : T ⟶ X := e ≫ B.actionHom B
  let pair : H.X ⟶ P := lift (𝟙 H.X) (toUnit H.X ≫ x)
  have hp : pair ≫ q = b ≫ B.domainInclusion B := by
    rw [hb]
    simp only [pair, q, lift_map, Category.id_comp, Category.comp_id]
  let b' := liftOver j pair (by
    rintro _ ⟨y, rfl⟩
    change pair.left y ∈ Set.range D.ι
    rw [Scheme.Opens.range_ι]
    change (pair ≫ q).left y ∈ (B.maximalTranslation B).domain
    rw [hp]
    exact (b.left y).property)
  have hb' : b' ≫ j = pair := liftOver_fac _ _ _
  have hb'e : b' ≫ e = b := by
    apply (cancel_mono (B.domainInclusion B)).mp
    rw [Category.assoc, he, ← Category.assoc, hb', hp]
  have hb'a : b' ≫ a = toUnit H.X ≫ x := by
    change b' ≫ e ≫ B.actionHom B = _
    rw [← Category.assoc, hb'e, hba]
  apply fixedPointActionAffineness k H X inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance x D a
  · exact ⟨b', hb', hb'a⟩
  · intro R v w hw
    change w ≫ e ≫ B.actionHom B = v
    rw [← Category.assoc]
    apply action_unit B v
    change w ≫ j = lift (toUnit R ≫ η[H.X]) v at hw
    rw [Category.assoc, he, ← Category.assoc, hw]
    simp only [q, lift_map, Category.comp_id, Category.assoc, IsMonHom.one_hom]
    rfl
  · intro g V hV w hw hwa
    change w ≫ j = lift (toUnit _ ≫ g) (Langlands.AlgebraicGeometry.AlgebraicSpace.ProperSchemeCover.openOverι X V) at hw
    have hr : (w ≫ e) ≫ B.domainInclusion B =
        lift (toUnit _ ≫ (g ≫ i.hom.hom)) (Langlands.AlgebraicGeometry.AlgebraicSpace.ProperSchemeCover.openOverι X V) := by
      rw [Category.assoc, he, ← Category.assoc, hw]
      simp only [q, lift_map, Category.comp_id, Category.assoc]
    have hn : (V : Set X.left).Nonempty :=
      ⟨x.left (IsLocalRing.closedPoint k), hV ⟨_, rfl⟩⟩
    have hg : g ≫ i.hom.hom = 1 :=
      action_faithful B (g ≫ i.hom.hom) V hn (w ≫ e) hr
        ((Category.assoc _ _ _).trans hwa)
    have : Mono i.hom.hom := Over.mono_of_mono_left _
    apply (cancel_mono i.hom.hom).mp
    rw [hg, MonObj.one_comp]

end Langlands.GroupScheme.GroupTranslationChart
