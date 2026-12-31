import Langlands.Endoscopy.Weighted.GenericFrameEvaluation
import Langlands.Endoscopy.Weighted.MarkedTorsionRigidity

/-! # Displacement of a regular frame by a Higgs automorphism -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme
open Langlands.Endoscopy.Weighted.CurvePowerBounds
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.HiggsFiber
open scoped HiggsPair

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
  {E : StabilizerEvaluation (G := G) b χ J.toGrp} (P : HiggsFiber X a χ h)
  {U : V.left.Opens} (he : E.IsRegularOn U) (v : P.pair ⟶ P.pair)
  {W Z : Over (family X S).left} (r : W ⟶ P.pair.bundle.X)
  (hr : Set.range (P.fieldAt r).left ⊆ U)

local notation "H" => CommGroupScheme.toGrp (centralizer X J a)
local notation "A" => familyGroup X G S
local notation "φ" => v.bundleMap.iso.hom

include he hr in
/-- In a regular frame there is a unique point of the centralizer whose
ordinary evaluation effects the given automorphism. -/
theorem existsUnique_displacement :
    ∃! j : W ⟶ (centralizer X J a).X, P.evaluate E r j • r = r ≫ φ := by
  have e : r ≫ P.liftField = (r ≫ φ) ≫ P.liftField := by
    rw [Category.assoc, ← cancel_mono (fieldInclusion a χ h), Category.assoc,
      Category.assoc, Category.assoc, P.liftField_fac, v.comm]
  obtain ⟨j, hj, huniq⟩ := P.existsUnique_translate he r (r ≫ φ) hr e
  refine ⟨j⁻¹, (P.action_apply E j r).symm.trans hj, fun z hz => ?_⟩
  apply inv_eq_iff_eq_inv.mp
  apply huniq
  rw [P.action_apply, translate, inv_inv, hz]

/-- The displacement uses direct evaluation, hence is inverse to the
point giving the translation in the twisting action. -/
def frameDisplacement : W ⟶ (centralizer X J a).X :=
  (P.existsUnique_displacement he v r hr).choose

theorem frameDisplacement_spec :
    P.evaluate E r (P.frameDisplacement he v r hr) • r = r ≫ φ :=
  (P.existsUnique_displacement he v r hr).choose_spec.1

/-- After arbitrary pullback, the same displacement works for every frame. -/
theorem frameDisplacement_apply (p : Z ⟶ W) (s : Z ⟶ P.pair.bundle.X) :
    P.evaluate E s (p ≫ P.frameDisplacement he v r hr) • s = s ≫ φ := by
  obtain ⟨g, hg, -⟩ := P.pair.bundle.simplyTransitive (p ≫ r) s
  have hp := congrArg (p ≫ ·) (P.frameDisplacement_spec he v r hr)
  rw [ModObj.comp_smul, P.evaluate_naturality, ← Category.assoc] at hp
  rw [← hg, P.evaluate_conjugate, ← mul_smul, inv_mul_cancel_right, mul_smul, hp,
    v.bundleMap.equivariant]

/-- Displacement is constant under changes of the chosen frame. -/
theorem frameDisplacement_invariant {R : Scheme.{u}} (i : R ⟶ (family X S).left)
    {T : Over R} (u : (Over.map i).obj T ⟶ P.pair.bundle.X)
    (hu : Set.range (P.fieldAt u).left ⊆ U) :
    FrameInvariant i (P.frameDisplacement he v u hu) := by
  intro D p q
  let s := (Over.map i).map p ≫ u
  have hs : Set.range (P.fieldAt s).left ⊆ U := by
    unfold s
    rw [← P.fieldAt_natural]
    rintro _ ⟨x, rfl⟩
    exact hu ⟨_, rfl⟩
  apply (P.existsUnique_displacement he v s hs).unique
  · exact P.frameDisplacement_apply he v u hu _ s
  · exact P.frameDisplacement_apply he v u hu _ s

/-- The morphism on the whole bundle giving the displacement by left
translation in the acting group, without a regularity assumption. -/
def bundleGauge : P.pair.bundle.X ⟶ (familyGroup X G S).X :=
  (P.pair.bundle.simplyTransitive (𝟙 _) φ).choose

theorem bundleGauge_spec : (r ≫ P.bundleGauge v) • r = r ≫ φ := by
  have e : P.bundleGauge v • 𝟙 _ = φ :=
    (P.pair.bundle.simplyTransitive (𝟙 _) φ).choose_spec.1
  have er := congrArg (r ≫ ·) e
  rwa [ModObj.comp_smul, Category.comp_id] at er

theorem bundleGauge_evaluate (p : Z ⟶ W) (s : Z ⟶ P.pair.bundle.X) :
    s ≫ P.bundleGauge v = P.evaluate E s (p ≫ P.frameDisplacement he v r hr) :=
  (P.pair.bundle.simplyTransitive s (s ≫ φ)).unique (P.bundleGauge_spec v s)
    (P.frameDisplacement_apply he v r hr p s)

theorem frameDisplacement_one (p : Z ⟶ W) (hp : (p ≫ r) ≫ φ = p ≫ r) :
    p ≫ P.frameDisplacement he v r hr = 1 := by
  have hs : Set.range (P.fieldAt (p ≫ r)).left ⊆ U := by
    rw [← P.fieldAt_natural]
    rintro _ ⟨x, rfl⟩
    exact hr ⟨_, rfl⟩
  apply (P.existsUnique_displacement he v (p ≫ r) hs).unique
  · exact P.frameDisplacement_apply he v r hr p _
  · rw [map_one, one_smul, hp]

end Langlands.Ngo.Hitchin.HiggsFiber
