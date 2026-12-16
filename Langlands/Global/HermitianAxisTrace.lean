import Langlands.Global.HermitianAxisLevel
import Langlands.Global.HermitianLevelLift

/-! # Transporting the axis change to trace coordinates -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

open Langlands.Shimura Set Module MeasureTheory MeasureTheory.Measure
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

variable {r : ℕ} {B R : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] [IsSimpleRing B]
    [CommRing R] [Algebra ℚ R] (σ : AlgebraInvolution ℚ B) (c : Basis (Fin r) ℚ (rationalLevels σ))
local notation "D" => (R ⊗[ℚ] B)
local notation "Y" => (Fin r → R)
local notation "τ" => σ.baseChange R

namespace FrameAxis
variable (s : FrameAxis) (b : (R ⊗[ℚ] B)ˣ)

private theorem lift_twist (x : Y) :
    traceLevelLift σ c R (traceLevelLinear σ c R (s.twistLevel τ b (traceLevelLift σ c R x))) =
      s.twistLevel τ b (traceLevelLift σ c R x) := by
  apply traceLevelLift_of_symmetric
  rw [s.twistLevel_adjoint,traceLevelLift_symmetric]

variable [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace (R ⊗[ℚ] B)]
    [IsModuleTopology R (R ⊗[ℚ] B)] [IsTopologicalRing (R ⊗[ℚ] B)]

private theorem continuous_traceTwist :
    Continuous (fun x : Y => traceLevelLinear σ c R (s.twistLevel τ b (traceLevelLift σ c R x))) := by
  have : ContinuousSMul R D := IsModuleTopology.toContinuousSMul R D
  exact (IsModuleTopology.continuous_of_linearMap (traceLevelLinear σ c R)).comp
    ((s.continuous_twistLevel τ b).comp (IsModuleTopology.continuous_of_linearMap
      (traceLevelLift σ c R)))

/-- Congruence by the axis right factor in symmetric trace coordinates. -/
def traceTwist : Y ≃ₜ+ Y where
  toFun x := traceLevelLinear σ c R (s.twistLevel τ b (traceLevelLift σ c R x))
  invFun x := traceLevelLinear σ c R (s.twistLevel τ b⁻¹ (traceLevelLift σ c R x))
  left_inv x := by
    dsimp only
    rw [s.lift_twist,← s.twistLevel_symm,AddEquiv.symm_apply_apply,traceLevelLinear_lift]
  right_inv x := by
    dsimp only
    rw [s.lift_twist,← s.twistLevel_symm,AddEquiv.apply_symm_apply,traceLevelLinear_lift]
  map_add' x y := by simp only [map_add]
  continuous_toFun := s.continuous_traceTwist σ c b
  continuous_invFun := s.continuous_traceTwist σ c b⁻¹

theorem traceLevelLift_traceTwist (x : Y) :
    traceLevelLift σ c R (s.traceTwist σ c b x) = s.twistLevel τ b (traceLevelLift σ c R x) :=
  s.lift_twist σ c b x

theorem traceTwist_traceLevelLinear {x : D} (hx : τ x = x) :
    s.traceTwist σ c b (traceLevelLinear σ c R x) = traceLevelLinear σ c R (s.twistLevel τ b x) := by
  change traceLevelLinear σ c R (s.twistLevel τ b (traceLevelLift σ c R _)) = _
  rw [traceLevelLift_of_symmetric σ c R hx]

variable [T2Space R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]
    [T2Space (R ⊗[ℚ] B)]

theorem measurePreserving_traceTwist {I : AddSubgroup D} {a d : Dˣ} {e : R}
    (h : IsComplementFrameTwist τ a d b e I) (H : IsFrameCongruenceLevel τ a.val I)
    (K : IsFrameCongruenceLevel τ d.val I) (ρ : Measure Y) [ρ.IsAddHaarMeasure]
    (hc : IsCompact (I : Set D)) (ho : IsOpen (I : Set D)) :
    MeasurePreserving (s.traceTwist σ c b) ρ ρ := by
  have : ContinuousSMul R D := IsModuleTopology.toContinuousSMul R D
  have hσ : Continuous τ := IsModuleTopology.continuous_of_linearMap (σ.baseChange R).linear
  let U := traceLevelLift σ c R ⁻¹' (I : Set D)
  have hu : IsCompact U := by
    have he : U = traceLevelLinear σ c R '' ((I : Set D) ∩ {x | τ x = x}) := by
      ext x
      constructor
      · exact fun hx => ⟨_,⟨hx,traceLevelLift_symmetric σ c R x⟩,traceLevelLinear_lift σ c R x⟩
      · rintro ⟨y,⟨hy,hs⟩,rfl⟩
        change traceLevelLift σ c R (traceLevelLinear σ c R y) ∈ I
        rwa [traceLevelLift_of_symmetric σ c R hs]
    rw [he]
    exact (hc.inter_right (isClosed_eq hσ continuous_id)).image
      (IsModuleTopology.continuous_of_linearMap _)
  have hp : IsOpen U := ho.preimage (IsModuleTopology.continuous_of_linearMap _)
  have hn : U.Nonempty := ⟨0, by change traceLevelLift σ c R 0 ∈ I; rw [map_zero]; exact I.zero_mem⟩
  have hi (x : Y) : s.traceTwist σ c b x ∈ U ↔ x ∈ U := by
    change traceLevelLift σ c R _ ∈ I ↔ traceLevelLift σ c R _ ∈ I
    rw [s.traceLevelLift_traceTwist,h.level_mem_iff s H K]
  refine measurePreserving_of_bijOn_compactOpen ρ _ hu hp hn
    ⟨fun x hx => (hi x).mpr hx,(s.traceTwist σ c b).injective.injOn,?_⟩
  intro y hy
  obtain ⟨x,rfl⟩ := (s.traceTwist σ c b).surjective y
  exact ⟨x,(hi x).mp hy,rfl⟩

end FrameAxis
end Langlands.Global.WeilSiegel
