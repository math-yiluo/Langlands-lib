import Langlands.Analysis.FiniteDimensionalKernelOperator
import Langlands.Representation.Archimedean.CompactSupportIntegratedAction
import Langlands.Representation.RealReductive.InducedCompactPictureAction

/-! # Hilbert–Schmidt integrated action in the compact picture -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open scoped CompactlySupported NNReal

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- The induced action remains jointly continuous on restriction to the zero group. -/
theorem isContinuousRepresentation_normalizedInductionRep_zeroGroup :
    IsContinuousRepresentation ((P.normalizedInductionRep δ ν).comp R.zeroGroup.subtype) := by
  let S := P.normalizedInductionSpace δ ν
  let q (p : R.zeroGroup × S) : G × S := ((p.1 : G), p.2)
  have hq : Continuous q := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  change Continuous ((fun p : G × S => P.normalizedInductionRep δ ν p.1 p.2) ∘ q)
  exact (P.isContinuousRepresentation_normalizedInductionRep δ ν).comp hq

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- The integrated induced representation on the slice, for continuous compactly supported
weights. -/
def compactSupportInductionAction (μ : Measure R.zeroGroup) [IsFiniteMeasureOnCompacts μ] :
    C_c(R.zeroGroup, ℂ) →ₗ[ℂ]
      (P.normalizedInductionSpace δ ν →L[ℂ] P.normalizedInductionSpace δ ν) :=
  integratedCompactSupportAction ((P.normalizedInductionRep δ ν).comp R.zeroGroup.subtype)
    (P.isContinuousRepresentation_normalizedInductionRep_zeroGroup δ ν) μ

@[simp]
theorem compactSupportInductionAction_apply (μ : Measure R.zeroGroup)
    [IsFiniteMeasureOnCompacts μ] (f : C_c(R.zeroGroup, ℂ)) (v : P.normalizedInductionSpace δ ν) :
    P.compactSupportInductionAction δ ν μ f v =
      ∫ g : R.zeroGroup, f g • P.normalizedInductionRep δ ν (g : G) v ∂μ :=
  rfl

variable [FiniteDimensional ℂ δ.Space]
  [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
  (μ : Measure R.zeroGroup) [IsHaarMeasure μ]
  (μL : Measure P.leviSlice) [IsHaarMeasure μL]
  (μN : Measure P.nilradicalSubgroup) [IsHaarMeasure μN]

/-- The bounded integrated action intertwines with the compact-picture kernel operator
through the inclusion into `L²(K)`, with the scalar of the forward Haar formula. -/
theorem exists_pos_map_and_comp_compactSupportInductionAction :
    ∃ c : ℝ≥0, 0 < c ∧
      μ = c • Measure.map P.inducingSliceCompactMul ((μL.prod μN).prod R.maximalCompactHaar) ∧
      ∀ f : C_c(R.zeroGroup, ℂ),
        (P.normalizedInductionSpace δ ν).subtypeL.comp
            (P.compactSupportInductionAction δ ν μ f) =
          ((c : ℝ) : ℂ) • (finiteDimensionalKernelOperator R.maximalCompactHaar
            (P.inducedCompactPictureKernel δ ν μL μN f)).comp
              (P.normalizedInductionSpace δ ν).subtypeL := by
  obtain ⟨c, hc, hμ, h⟩ := P.exists_pos_map_and_integral_inducedCompactPictureKernel δ ν μL μN μ
  refine ⟨c, hc, hμ, fun f => ?_⟩
  apply ContinuousLinearMap.ext
  apply congrFun ((P.denseRange_normalizedInductionEmbed δ ν).equalizer
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) ?_)
  funext F
  let A := finiteDimensionalKernelOperator R.maximalCompactHaar
    (P.inducedCompactPictureKernel δ ν μL μN f)
  change ((P.compactSupportInductionAction δ ν μ f (P.normalizedInductionEmbed δ ν F) :
    P.normalizedInductionSpace δ ν) : Lp δ.Space 2 R.maximalCompactHaar) =
      ((c : ℝ) : ℂ) • A (P.normalizedInductionRestrict δ ν F)
  rw [P.compactSupportInductionAction_apply, ← P.toLp_integratedInductionCompactProfile δ ν μ f F]
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := R.maximalCompactHaar) (𝕜 := ℂ)
      (P.integratedInductionCompactProfile δ ν μ f F),
    Lp.coeFn_smul ((c : ℝ) : ℂ) (A (P.normalizedInductionRestrict δ ν F)),
    finiteDimensionalKernelOperator_ae_apply R.maximalCompactHaar
      (P.inducedCompactPictureKernel δ ν μL μN f) (P.normalizedInductionRestrict δ ν F)]
    with k hprofile hsv hA
  rw [hprofile, hsv, Pi.smul_apply, hA, P.integratedInductionCompactProfile_apply, h f F k,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  congr 1
  apply integral_congr_ae
  filter_upwards [P.coeFn_normalizedInductionRestrict δ ν F] with k' hk'
  rw [hk']

/-- The integrated action intertwines with the compact-picture kernel operator after
multiplication by a positive Haar scalar independent of the weight. -/
theorem exists_pos_comp_compactSupportInductionAction :
    ∃ c : ℝ≥0, 0 < c ∧
      ∀ f : C_c(R.zeroGroup, ℂ),
        (P.normalizedInductionSpace δ ν).subtypeL.comp
            (P.compactSupportInductionAction δ ν μ f) =
          ((c : ℝ) : ℂ) • (finiteDimensionalKernelOperator R.maximalCompactHaar
            (P.inducedCompactPictureKernel δ ν μL μN f)).comp
              (P.normalizedInductionSpace δ ν).subtypeL := by
  obtain ⟨c, hc, _, h⟩ := P.exists_pos_map_and_comp_compactSupportInductionAction δ ν μ μL μN
  exact ⟨c, hc, h⟩

include μL μN in
/-- With finite-dimensional inducing coefficients, every continuous compactly supported
weight has Hilbert–Schmidt integrated action on the induced Hilbert space. -/
theorem isHilbertSchmidt_compactSupportInductionAction (f : C_c(R.zeroGroup, ℂ)) :
    IsHilbertSchmidt (P.compactSupportInductionAction δ ν μ f) := by
  obtain ⟨c, _, h⟩ := P.exists_pos_comp_compactSupportInductionAction δ ν μ μL μN
  let S := P.normalizedInductionSpace δ ν
  let A := finiteDimensionalKernelOperator R.maximalCompactHaar
    (P.inducedCompactPictureKernel δ ν μL μN f)
  have hcomp : P.compactSupportInductionAction δ ν μ f =
      ((c : ℝ) : ℂ) • S.orthogonalProjectionOnto.comp (A.comp S.subtypeL) := by
    ext1 x
    have hx := DFunLike.congr_fun (h f) x
    change S.subtypeL (P.compactSupportInductionAction δ ν μ f x) =
      ((c : ℝ) : ℂ) • A (S.subtypeL x) at hx
    simpa only [map_smul, Submodule.subtypeL_apply,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, _root_.smul_apply,
      ContinuousLinearMap.comp_apply] using
        congrArg S.orthogonalProjectionOnto hx
  rw [hcomp]
  exact isHilbertSchmidt_smul _ _ (isHilbertSchmidt_postcomp _ _
    (isHilbertSchmidt_precomp _ _ (isHilbertSchmidt_finiteDimensionalKernelOperator _ _)))

end Langlands.RealReductive.ParabolicPair
