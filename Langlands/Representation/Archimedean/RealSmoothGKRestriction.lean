import Langlands.Representation.Archimedean.RealSmoothGKImageClosure
import Langlands.Representation.Archimedean.RealSmoothGKCompactClosure
import Langlands.Representation.Archimedean.RealSmoothCompactFiniteDensity
import Langlands.Representation.Archimedean.SmoothBanachRestriction

/-! # Smooth Banach realizations of compact- and Lie-stable algebraic subspaces -/

noncomputable section

open Set Topology
open scoped Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open DerivativeSmoothVectors

attribute [local instance 100] LieRing.ofAssociativeRing

universe uV uE

local notation:max "G" n:max => Langlands.GeneralLinear n ℝ
local notation:max "K" n:max => Matrix.unitaryGroup (Fin n) ℝ
local notation:max "L" n:max => ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ
local notation:max "I" n:max => matrixModel ℝ n
local notation:max "D" n:max R:max => DerivativeSmoothVectors (I n) R
local notation:max "ε" n:max R:max => derivativeCLM (I n) R []

/-- Completing the image of an embedded admissible real Harish-Chandra module
gives an invariant Banach subspace with precisely the original compact-finite
image and with smooth range its closure in the original smooth topology. -/
def RealSmoothGKRestrictionStatement : Prop :=
  ∀ (n : ℕ) (V : Type uV) [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (K n) V) (π : (L n) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (R : G n →* (E →L[ℂ] E)) (e : V →ₗ[ℂ] D n R),
    IsRealGKModule n ρ π → IsAdmissibleGKModule ρ → IsContinuousRepresentation R →
    Function.Injective e → IsSmoothGKIntertwiner ℝ n R ρ π e →
    let U := ((ε n R).toLinearMap.comp e).range.topologicalClosure
    ∃ (hUG : ∀ g x, x ∈ U → R g x ∈ U),
      let S := banachRestriction R U hUG
      IsContinuousRepresentation S ∧
      ∃ J : D n S →L[ℂ] D n R,
        IsClosedEmbedding J ∧ J.toLinearMap.range = e.range.topologicalClosure ∧
        (smoothKFinite ℝ n S).map J.toLinearMap = e.range ∧
        ∀ g v, J (representation (I n) S g v) = representation (I n) R g (J v)

theorem realSmoothGKRestriction : RealSmoothGKRestrictionStatement.{uV,uE} := by
  intro n V _ _ ρ π E _ _ _ R e hGK hadm hR he₀ he U
  have hUG : ∀ g x, x ∈ U → R g x ∈ U :=
    realSmoothGKImageClosure n V ρ π E R e E R e hGK hadm he₀ he hR he
  let S := banachRestriction R U hUG
  have hU : IsClosed (U : Set E) := Submodule.isClosed_topologicalClosure _
  let _ : CompleteSpace U := hU.completeSpace_coe
  obtain ⟨hS, J, hJ, hJR, hJG, _⟩ := smoothBanachRestriction R U hUG hR hU
  let κS : Representation ℂ (K n) (D n S) := (representation (I n) S).comp Unitary.toUnits
  let κR : Representation ℂ (K n) (D n R) := (representation (I n) R).comp Unitary.toUnits
  let T := J.toLinearMap.intertwiningMap_of_isIntertwiningMap κS κR (fun k v => hJG (Unitary.toUnits k) v)
  have hK (v : D n S) : J v ∈ smoothKFinite ℝ n R ↔ v ∈ smoothKFinite ℝ n S :=
    FiniteVectors.isFiniteVector_map_iff T hJ.injective v
  have heR : e.range = smoothKFinite ℝ n R ⊓ J.toLinearMap.range :=
    (realSmoothGKCompactClosure n V ρ π E R e hGK hadm hR he).trans
      (congrArg (fun W => smoothKFinite ℝ n R ⊓ W) hJR.symm)
  have hmap : (smoothKFinite ℝ n S).map J.toLinearMap = e.range := by
    rw [heR]
    ext v
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(hK z).mpr hz, J.toLinearMap.mem_range_self z⟩
    · rintro ⟨hv, ⟨z, rfl⟩⟩
      exact ⟨z, (hK z).mp hv, rfl⟩
  have hC : J.toLinearMap.range = e.range.topologicalClosure := by
    apply SetLike.coe_injective
    change range J = closure (e.range : Set (D n R))
    rw [← hmap, Submodule.map_coe]
    change range J = closure ((J : D n S → D n R) '' (smoothKFinite ℝ n S : Set (D n S)))
    rw [hJ.closure_image_eq,
      (realSmoothCompactFiniteDensity n U S hS).closure_eq, image_univ]
  exact ⟨hUG, hS, J, hJ, hC, hmap, hJG⟩

end Langlands.Archimedean
