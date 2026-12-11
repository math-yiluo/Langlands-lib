import Langlands.Representation.RealReductive.InducedCompactPictureCovariance
import Langlands.Representation.RealReductive.InducedCompactPictureHilbertSchmidt
import Langlands.Representation.RealReductive.InductionSmoothing

/-! # Extension by zero of the compact-picture kernel -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported InnerProductSpace NNReal

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

private theorem action_adjoint_eq_inv (hδ : δ.IsUnitary) (m : P.zeroLeviSubgroup) :
    (δ.action m).adjoint = δ.action m⁻¹ := by
  ext1 a
  apply ext_inner_right ℂ
  intro b
  rw [ContinuousLinearMap.adjoint_inner_left]
  have h := hδ m (δ.action m⁻¹ a) b
  rwa [P.action_action_inv δ m a] at h

variable
  [FiniteDimensional ℂ δ.Space]
  [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
  (μL : Measure P.leviSlice) [IsHaarMeasure μL]
  (μN : Measure P.nilradicalSubgroup) [IsHaarMeasure μN]

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- A row of the kernel, with the fibrewise adjoint evaluated at a fixed vector. -/
def inducedCompactPictureKernelAdjointRow (f : C_c(R.zeroGroup, ℂ))
    (k : R.maximalCompact) (a : δ.Space) : C(R.maximalCompact, δ.Space) :=
  let B := P.inducedCompactPictureKernel δ ν μL μN f
  ⟨fun y => (B (k, y)).adjoint a,
    (ContinuousLinearMap.adjoint.continuous.comp
      (B.continuous.comp (continuous_const.prodMk continuous_id))).clm_apply continuous_const⟩

private theorem kernelAdjointRow_toLp_mem (hδ : δ.IsUnitary) (f : C_c(R.zeroGroup, ℂ))
    (k : R.maximalCompact) (a : δ.Space) :
    ContinuousMap.toLp 2 R.maximalCompactHaar ℂ
        (P.inducedCompactPictureKernelAdjointRow δ ν μL μN f k a) ∈
      P.normalizedInductionSpace δ ν := by
  apply P.toLp_mem_normalizedInductionSpace δ ν
  intro y m hk hm
  let m' : R.maximalCompact := ⟨m, hk⟩
  change (P.inducedCompactPictureKernel δ ν μL μN f (k, y * m')).adjoint a =
    δ.action ⟨m, hm⟩⁻¹ ((P.inducedCompactPictureKernel δ ν μL μN f (k, y)).adjoint a)
  rw [P.inducedCompactPictureKernel_mul_right δ ν μL μN f k y m' hm,
    ContinuousLinearMap.adjoint_comp, P.action_adjoint_eq_inv δ hδ]
  rfl

/-- The kernel operator annihilates the orthogonal complement of the induced Hilbert space. -/
theorem finiteDimensionalKernelOperator_eq_zero_of_mem_orthogonal (hδ : δ.IsUnitary)
    (f : C_c(R.zeroGroup, ℂ)) (v : Lp δ.Space 2 R.maximalCompactHaar)
    (hv : v ∈ (P.normalizedInductionSpace δ ν)ᗮ) :
    finiteDimensionalKernelOperator R.maximalCompactHaar
      (P.inducedCompactPictureKernel δ ν μL μN f) v = 0 := by
  let B := P.inducedCompactPictureKernel δ ν μL μN f
  apply Lp.ext
  filter_upwards [finiteDimensionalKernelOperator_ae_apply R.maximalCompactHaar B v,
    Lp.coeFn_zero δ.Space 2 R.maximalCompactHaar] with k hk hzero
  rw [hk, hzero]
  change (∫ y, B (k, y) (v y) ∂R.maximalCompactHaar) = 0
  apply ext_inner_left ℂ
  intro a
  rw [inner_zero_right]
  let row := P.inducedCompactPictureKernelAdjointRow δ ν μL μN f k a
  let q := ContinuousMap.toLp 2 R.maximalCompactHaar ℂ row
  have hq : q ∈ P.normalizedInductionSpace δ ν :=
    P.kernelAdjointRow_toLp_mem δ ν μL μN hδ f k a
  have horth := Submodule.inner_right_of_mem_orthogonal hq hv
  rw [L2.inner_def] at horth
  have hi := integrable_continuousKernel_apply R.maximalCompactHaar B v k
  change (innerSL ℂ a) (∫ y, B (k, y) (v y) ∂R.maximalCompactHaar) = 0
  rw [← (innerSL ℂ a).integral_comp_comm hi, ← horth]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := R.maximalCompactHaar)
    (𝕜 := ℂ) row] with y hy
  change ⟪a, B (k, y) (v y)⟫_ℂ = ⟪q y, v y⟫_ℂ
  rw [hy, ← ContinuousLinearMap.adjoint_inner_left (B (k, y))]
  rfl

variable (μ : Measure R.zeroGroup) [IsHaarMeasure μ]

/-- The kernel operator on the full `L²` space is the extension by zero of the
integrated action after multiplication by the scalar of the forward Haar formula. -/
theorem exists_pos_map_and_comp_compactSupportInductionAction_orthogonalProjection
    (hδ : δ.IsUnitary) :
    ∃ c : ℝ≥0, 0 < c ∧
      μ = c • Measure.map P.inducingSliceCompactMul ((μL.prod μN).prod R.maximalCompactHaar) ∧
      ∀ f : C_c(R.zeroGroup, ℂ),
        (P.normalizedInductionSpace δ ν).subtypeL.comp
            ((P.compactSupportInductionAction δ ν μ f).comp
              (P.normalizedInductionSpace δ ν).orthogonalProjectionOnto) =
          ((c : ℝ) : ℂ) • finiteDimensionalKernelOperator R.maximalCompactHaar
            (P.inducedCompactPictureKernel δ ν μL μN f) := by
  obtain ⟨c, hc, hμ, h⟩ := P.exists_pos_map_and_comp_compactSupportInductionAction δ ν μ μL μN
  refine ⟨c, hc, hμ, fun f => ?_⟩
  let S := P.normalizedInductionSpace δ ν
  let A := finiteDimensionalKernelOperator R.maximalCompactHaar
    (P.inducedCompactPictureKernel δ ν μL μN f)
  ext1 v
  have hv := DFunLike.congr_fun (h f) (S.orthogonalProjectionOnto v)
  change S.subtypeL (P.compactSupportInductionAction δ ν μ f (S.orthogonalProjectionOnto v)) =
    ((c : ℝ) : ℂ) • A (S.starProjection v) at hv
  have hzero : A (v - S.starProjection v) = 0 :=
    P.finiteDimensionalKernelOperator_eq_zero_of_mem_orthogonal δ ν μL μN hδ f _
      (S.sub_starProjection_mem_orthogonal v)
  rw [map_sub, sub_eq_zero] at hzero
  rw [← hzero] at hv
  exact hv

/-- After Haar normalization, the kernel operator on the full `L²` space is the
extension by zero of the integrated action on the induced Hilbert space. -/
theorem exists_pos_comp_compactSupportInductionAction_orthogonalProjection (hδ : δ.IsUnitary) :
    ∃ c : ℝ≥0, 0 < c ∧
      ∀ f : C_c(R.zeroGroup, ℂ),
        (P.normalizedInductionSpace δ ν).subtypeL.comp
            ((P.compactSupportInductionAction δ ν μ f).comp
              (P.normalizedInductionSpace δ ν).orthogonalProjectionOnto) =
          ((c : ℝ) : ℂ) • finiteDimensionalKernelOperator R.maximalCompactHaar
            (P.inducedCompactPictureKernel δ ν μL μN f) := by
  obtain ⟨c, hc, _, h⟩ :=
    P.exists_pos_map_and_comp_compactSupportInductionAction_orthogonalProjection δ ν μL μN μ hδ
  exact ⟨c, hc, h⟩

end Langlands.RealReductive.ParabolicPair
