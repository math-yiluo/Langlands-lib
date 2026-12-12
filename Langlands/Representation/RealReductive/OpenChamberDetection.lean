import Langlands.Representation.RealReductive.CoefficientAsymptoticsStatement
import Langlands.Representation.RealReductive.LanglandsClassification.MinimalIwasawaCoordinates
import Langlands.Representation.RealReductive.PositiveCartanChamber

/-! # Detection of continuous functions on the open Cartan chamber -/

noncomputable section

set_option autoImplicit false

open Filter Set
open scoped Topology

universe u v

namespace Langlands.RealReductive.ParabolicPair

open private trace_max_conditions adjoint_mem_pSpace from
  Langlands.Representation.RealReductive.PositiveCartanChamber
open private mem_of_centralizes_maximalAbelian from
  Langlands.Representation.RealReductive.IwasawaLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local instance openChamberNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance openChamberNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸

/-- Every group element has a compact-split-compact decomposition with split
coordinate in the closed chamber of the chosen minimal parabolic. -/
theorem exists_mul_exp_mul_closedChamber (hP : P.IsMinimal) (g : G) :
    ∃ (H : P.splitPart), H ∈ P.closedPositiveChamber ∧ ∃ k₁ k₂ : R.maximalCompact,
      g = (k₁ : G) * (P.splitPartExp H : G) * (k₂ : G) := by
  let d := P.minimalIwasawaCoordinates hP
  obtain ⟨e, he⟩ := (cartanDecomposition 𝔸 G R).1
  obtain ⟨⟨k, X⟩, hg⟩ := e.surjective g
  rw [show e (k, X) = (k : G) * R.exp X from congrFun he (k, X)] at hg
  let D : R.lieAlgebra := d.direction
  have hD : D ∈ R.pSpace := d.isMaximalAbelian.prop.1 d.direction.property
  let F (k : R.maximalCompact) :=
    involutionTraceForm R.dagger (R.adjoint (k : G) X : R.lieAlgebra) D
  have hc : Continuous F := by
    let U : R.maximalCompact → 𝔸ˣ := fun k => R.toUnits (k : G)
    have hU : Continuous U := R.isClosedEmbedding.continuous.comp continuous_subtype_val
    have hco : Continuous (fun k : R.maximalCompact =>
        ((R.adjoint (k : G) X : R.lieAlgebra) : 𝔸)) := by
      simp only [R.coe_adjoint_apply]
      exact ((Units.continuous_val.comp hU).mul continuous_const).mul
        (Units.continuous_val.comp hU.inv)
    exact (((involutionTraceForm R.dagger).flip (D : 𝔸)).continuous_of_finiteDimensional).comp hco
  let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  obtain ⟨k₀, -, hk₀⟩ := isCompact_univ.exists_isMaxOn
    (univ_nonempty : (univ : Set R.maximalCompact).Nonempty) hc.continuousOn
  let T := R.adjoint (k₀ : G) X
  have hT : T ∈ R.pSpace := adjoint_mem_pSpace R k₀ X.property
  have hmax (j : R.maximalCompact) :
      involutionTraceForm R.dagger (R.adjoint (j : G) T : R.lieAlgebra) D ≤
        involutionTraceForm R.dagger (T : 𝔸) D := by
    have hm : F (j * k₀) ≤ F k₀ := hk₀ (show j * k₀ ∈ univ from trivial)
    simpa only [F, T, Subgroup.coe_mul, map_mul, LinearEquiv.mul_apply] using hm
  obtain ⟨hcomm, hroots⟩ := trace_max_conditions R T D hT hD hmax
  have hcomm' : ⁅D, T⁆ = 0 := by rw [← lie_skew, hcomm, neg_zero]
  have hsplit : T ∈ d.split := mem_of_centralizes_maximalAbelian R d.isMaximalAbelian hT
    ((d.isRegular T).mp hcomm')
  let H := (P.minimalIwasawaSplitEquiv hP).symm ⟨T, hsplit⟩
  refine ⟨H, ?_, k * k₀⁻¹, k₀, ?_⟩
  · intro α hα
    have hroot := hα.1.2
    obtain ⟨Y, hY, hY₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hroot
    let Y' : R.lieAlgebra := ⟨Y, (P.mem_rootSpace.mp hY).1⟩
    have hbracket (H' : P.splitPart) :
        ⁅P.splitLieMap H', Y'⁆ = α H' • Y' :=
      Subtype.ext ((P.mem_rootSpace.mp hY).2 H')
    exact hroots Y' (α H) (α P.regularElement) (fun hz => hY₀ (congrArg Subtype.val hz))
      (hbracket H) (hbracket P.regularElement) hα.2
  · rw [← hg]
    change (k : G) * R.exp (X : R.lieAlgebra) =
      (k : G) * (k₀ : G)⁻¹ * R.exp T * (k₀ : G)
    simp only [T, R.exp_adjoint_eq, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]

/-- A continuous function is determined by the restrictions of its compact
translates to the open chamber of a minimal parabolic. -/
def OpenChamberDetectionStatement : Prop :=
  P.IsMinimal → ∀ f : G → ℂ, Continuous f →
    (∀ (k₁ k₂ : R.maximalCompact) (H : P.splitPart), H ∈ P.openPositiveChamber →
      f ((k₁ : G) * (P.splitPartExp H : G) * (k₂ : G)) = 0) →
    f = 0

theorem openChamberDetection : OpenChamberDetectionStatement P := by
  intro hP f hf hzero
  funext g
  obtain ⟨H, hH, k₁, k₂, rfl⟩ := P.exists_mul_exp_mul_closedChamber hP g
  let Y (t : ℝ) := H + t • P.regularElement
  let F (t : ℝ) := f ((k₁ : G) * (P.splitPartExp (Y t) : G) * (k₂ : G))
  have hY : Continuous Y := continuous_const.add (continuous_id.smul continuous_const)
  have hE : Continuous (fun H : P.splitPart => (P.splitPartExp H : G)) :=
    R.continuous_exp.comp (P.splitLieMap.continuous_of_finiteDimensional)
  have hF : Continuous F := hf.comp ((continuous_const.mul (hE.comp hY)).mul continuous_const)
  have hz : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), F t = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    apply hzero _ _ _
    intro α hα
    change 0 < α (H + t • P.regularElement)
    rw [map_add, map_smul, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (hH α hα) (mul_pos ht hα.2)
  have hlim : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) := hF.continuousAt.continuousWithinAt
  have hlim₀ : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
    tendsto_const_nhds.congr' (hz.mono fun _ ht => ht.symm)
  simpa only [F, Y, zero_smul, add_zero, Pi.zero_apply] using tendsto_nhds_unique hlim hlim₀

end Langlands.RealReductive.ParabolicPair
