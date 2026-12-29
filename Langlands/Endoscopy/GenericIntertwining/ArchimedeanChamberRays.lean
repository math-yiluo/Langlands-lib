import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitRays
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallSL2

/-! # Split charts for the identity representatives of adjacent chambers -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  Langlands.LocalFactor Langlands.LocalFactor.Archimedean ArchimedeanFactors _root_.MeasureTheory
  WeylLift WeylLift.CompactLabel RootFourier Module
open scoped NNReal Matrix

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P S T : ParabolicPair R} {F : Type*} [RCLike F]

/-- Split ray data for the two complementary exponential subgroups of a wall
with identity representative. -/
def ChamberRay (w : WeylLift P T) (H : P.splitPart)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ω : Dual ℂ σ.Space)
    (L : WallSpectrum) : Prop :=
  w.rep = 1 ∧ SplitRay (R.expSet w.inverseLift.reverseSpace) (R.expSet w.reverseSpace) H σ ω L

private theorem exp_subset (w : WeylLift P T) :
    R.expSet w.reverseSpace ⊆ (T.nilradicalSubgroup : Set G) := by
  rintro _ ⟨X, hX, rfl⟩
  exact T.exp_mem_nilradicalSubgroup (show (X : 𝔸) ∈ T.nilradical from hX.1)

theorem RayChart.rootMap {w : WeylLift P T} {ι : SL2.G F →ₜ* G} {H : P.splitPart}
    {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ω : Dual ℂ σ.Space} {η : Fˣ → ℂˣ}
    (h : RayChart ι (R.expSet w.inverseLift.reverseSpace) (R.expSet w.reverseSpace) H σ ω η)
    (hw : w.rep = 1) : Wall.RootMap w H ι := by
  refine ⟨hw, h.compact, ?_, ?_, h.diagonal⟩
  · intro x
    apply exp_subset w.inverseLift
    rw [← h.images.upper]
    exact ⟨x,rfl⟩
  · intro x
    apply exp_subset w
    rw [← h.images.lower]
    exact ⟨x,rfl⟩

variable {D : RootSpectrum S} {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup}
  {ω : Dual ℂ σ.Space} {α : Dual ℝ S.splitPart}

set_option maxHeartbeats 800000 in
theorem SplitRay.toChamber (X Y : S.splitPart) (ha : α ∈ (labeling S).pos (chamber X))
    (he : (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) α)
    (h : SplitRay (S.rayExp α) (S.rayExp (-α)) (D.axis α) σ ω (D.blocks α)) :
    ChamberRay ((chamber X).lift.ratio (chamber Y).lift) (D.axisAt (chamber X) α)
      ((chamber X).lift.act σ) ω (D.blocks α) := by
  refine ⟨chamber_ratio_rep X Y, ?_⟩
  have hp := (chamber X).lift.rayExp_cross (chamber Y).lift ha he
  have hn := (chamber X).lift.rayExp_cross_neg (chamber Y).lift ha he
  rw [show (chamber X).lift.rep = 1 from rfl, inv_one, map_one,
    show (⇑(1 : MulAut G)) = id from rfl, Set.image_id] at hp
  rw [show (chamber Y).lift.rep = 1 from rfl, inv_one, map_one,
    show (⇑(1 : MulAut G)) = id from rfl, Set.image_id] at hn
  rw [ratio_inverse, hp, hn]
  generalize D.blocks α = L at h ⊢
  cases h with
  | real d hd a c hc ha chart =>
    exact .real d hd a c hc ha ⟨chart.images, chart.compact, chart.diagonal, chart.weight⟩
  | complex d hd a c hc ha chart =>
    exact .complex d hd a c hc ha ⟨chart.images, chart.compact, chart.diagonal, chart.weight⟩

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
