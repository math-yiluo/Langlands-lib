import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRayPlane
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanAngularRay

/-! # Complex wall charts from fixed absolute root homomorphisms -/
noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical.RootModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.LinearLieGroup
open ClassicalTits ClassicalWeight ClassicalAdjoint LiftScalar
open SmoothModel SmoothModel.Wall SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open scoped _root_.Matrix Classical Pointwise

universe v

variable {n : ℕ} {κ : Kind} {K : Type*} [RCLike K]
  [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {S T : ParabolicPair R} {L : Levi κ n}

/-- One homomorphism and two real coordinate comparisons for each signed
absolute coroot, in the fixed frame and the fixed real bases. -/
def ComplexPlanes (J : RootModel L S) (F : Frame κ n ℂ G) (B : RootBases S) : Prop :=
  ∀ α ∈ positive κ n ∪ -positive κ n, ∃ ι : SL2.G ℂ →ₜ* G,
    (∀ k : SL2.G ℂ, k.valᴴ * k.val = 1 → ι k ∈ R.maximalCompact) ∧
    (∀ t, ι (sl2Diag (splitScale ℂ t)) = S.splitPartExp (t • J.matrices.eval α)) ∧
    B.ComplexPlane (S.raySpace (-J.absoluteRay α)) (fun z => ι (sl2Lower z)) ∧
    B.ComplexPlane (S.raySpace (J.absoluteRay α)) (fun z => ι (sl2Upper (-z))) ∧
    ∀ z : ℂˣ, ‖z.val‖ = 1 → F.read (ι (sl2Diag z)) = torus κ ℂ α z

variable {J : RootModel L S} {F : Frame κ n ℂ G} {B : RootBases S} {f : WeylLift T S}

private theorem exp_at (hf : f.rep = 1) (X : T.splitPart) (Y : S.splitPart) (t : ℝ) :
    (S.splitPartExp (t • Y) : G) =
      ((chamber X).pair.splitPartExp (t • (chamber X).lift.split.symm (f.split Y)) : G) := by
  change _ = (T.splitPartExp (t • f.split Y) : G)
  rw [S.coe_splitPartExp, T.coe_splitPartExp]
  apply congrArg R.exp
  apply Subtype.ext
  change t • Y.val = t • (f.split Y).val
  rw [f.split_eq_ad, hf, inv_one, R.ad_one]

set_option maxHeartbeats 1200000 in
theorem ComplexPlanes.charts (hc : J.ComplexPlanes F B) (hL : L.Standard)
    (h : L.splitCenter = ⊤) (hf : f.rep = 1) {D : RootBases T}
    (hd : Set.range D.vector = Set.range B.vector) : J.ComplexChartsAt f F D := by
  intro X Y α ha δ hp _ he
  obtain ⟨ι, hk, ht, hl, hu, hz⟩ := hc α ha
  have hr : J.absoluteRay α ∈ S.rootDirections.roots := ⟨_, (J.absoluteRoot hL h ha).1, rfl⟩
  obtain ⟨hn, hpos⟩ := crossing_spaces hp he
  have h₁ : T.raySpace (-δ) = S.raySpace (-J.absoluteRay α) := by
    rw [show -δ = S.mapDirection T f.split (-J.absoluteRay α) from
      (ParabolicPair.mapDirection_neg f.split _).symm]
    exact raySpace_of_one hf (S.rootDirections.neg hr)
  have h₂ : T.raySpace δ = S.raySpace (J.absoluteRay α) := raySpace_of_one hf hr
  have h₃ := hn.trans h₁
  have h₄ := hpos.trans h₂
  refine ⟨ι, ⟨chamber_ratio_rep X Y, hk, ?_, hl.radical h₃, ?_⟩,
    hl.coordinate h₃ (b := (chamber Y).lift) rfl hd,
    hu.coordinate h₄ (b := (chamber X).lift) rfl hd, hz⟩
  · intro z
    simpa only [neg_neg] using hu.radical h₄ (-z)
  · intro t
    exact (ht t).trans (exp_at hf X _ t)

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical.RootModel
