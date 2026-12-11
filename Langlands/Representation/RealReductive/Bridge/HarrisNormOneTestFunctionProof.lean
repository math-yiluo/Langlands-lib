import Langlands.Representation.RealReductive.Bridge.HarrisNormOneTestFunctionStatement
import Langlands.Representation.RealReductive.Bridge.HarrisNormOneScopeProof

/-! # Extension of smooth tests on the Harris norm-one realization -/

noncomputable section

open Langlands.Shimura Langlands.Shimura.KottwitzReal Langlands.LinearLieGroup
open scoped TensorProduct Manifold ContDiff

namespace Langlands.RealReductive.Bridge

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W] [FiniteDimensional L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false
set_option quotPrecheck false

local notation "σ" => D.rationalInvolution
local notation "G₁" => ↥(normOne σ)
local notation "R" => harrisSimilitude D C
local notation "S" => harrisNormOneRealReductive D C
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "M" => SimilitudeAmbient A

set_option maxHeartbeats 1200000 in
/-- Extend the pullback of a smooth compactly supported function along the
norm-one section, with the coefficient character on the positive split centre. -/
theorem harrisNormOneTestFunction : HarrisNormOneTestFunctionStatement D C ρ := by
  let : Module.Finite ℚ A := D.finite_rat
  let := moduleNormedRing M
  let := moduleNormedAlgebra M
  have := moduleNormedRing_completeSpace M
  let := (S).rangeChartedSpace
  let := (S).expChartedSpace
  have := (S).lieGroup ∞
  intro hirr hr χ hχ f hf hc
  let e := harrisNormOneSectionEquiv D C
  let F : G₁ → ℂ := fun g => f (e g).val
  have hFsmooth : IsSmoothOnNormOne σ F := by
    intro d b g₀
    let : TopologicalSpace B := moduleTopology ℝ B
    have : IsModuleTopology ℝ B := ⟨rfl⟩
    let := moduleNormedRing B
    let := moduleNormedAlgebra B
    let U (g : G₁) : M := ((S).toUnits (e g).val : M)
    let p (y : Fin d → ℝ) : M := (b.symm y, 1)
    have hp (g : G₁) : p (b g.val.realElement) = U g := by
      have hker : g.val ∈ (multiplier σ).ker :=
        normOne_eq_multiplier_ker_of_rank D C hr ▸ g.property
      change multiplier σ g.val = 1 at hker
      change (b.symm (b g.val.realElement), (1 : ℝ)) =
        (g.val.realElement, (g.val.val.2 : ℝ))
      rw [b.symm_apply_apply]
      exact congrArg (fun r : ℝˣ => (g.val.realElement, (r : ℝ))) hker.symm
    let pair : (B × ℝ) →L[ℝ] M :=
      (show (B × ℝ) →ₗ[ℝ] M from LinearMap.id).toContinuousLinearMap
    have hpSmooth : ContDiff ℝ ∞ p :=
      pair.contDiff.comp (b.symm.toLinearMap.toContinuousLinearMap.contDiff.prodMk contDiff_const)
    let q (y : Fin d → ℝ) : M := U g₀⁻¹ * p y
    have hq : ContDiff ℝ ∞ q := contDiff_const.mul hpSmooth
    have hqg (g : G₁) : q (b g.val.realElement) = ((S).toUnits ((e g₀).val⁻¹ * (e g).val) : M) := by
      change U (g₀⁻¹) * p (b g.val.realElement) = _
      rw [hp]
      change ((S).toUnits (e (g₀⁻¹)).val : M) * ((S).toUnits (e g).val : M) = _
      rw [map_inv]
      exact (congrArg (fun z : Mˣ => (z : M))
        (map_mul (S).toUnits (e g₀).val⁻¹ (e g).val)).symm
    let L := (S).isExpLieAlgebra
    let Ω := q ⁻¹' L.nhdOne
    let ψ (y : Fin d → ℝ) : (S).lieAlgebra :=
      subspaceProj (S).lieAlgebra.toSubmodule ((expPartialHomeomorph M).symm (q y))
    have hψ : ContDiffOn ℝ ∞ ψ Ω :=
      (subspaceProj (S).lieAlgebra.toSubmodule).contDiff.comp_contDiffOn
        ((contDiffOn_expPartialHomeomorph_symm M).comp hq.contDiffOn
          (fun _ hy => L.nhdOne_subset_target hy))
    have hExp : ContMDiff 𝓘(ℝ, (S).lieAlgebra) 𝓘(ℝ, (S).lieAlgebra) ∞ (S).exp :=
      ((S).contMDiff_rangeEquiv_and_symm ∞).2.comp L.contMDiff_expG
    have hModel : ContDiff ℝ ∞ (fun X : (S).lieAlgebra => f ((e g₀).val * (S).exp X)) :=
      (hf.comp (contMDiff_const.mul hExp)).contDiff
    refine ⟨Ω, fun y => f ((e g₀).val * (S).exp (ψ y)), L.isOpen_nhdOne.preimage hq.continuous,
      ?_, hModel.comp_contDiffOn hψ, ?_⟩
    · change q (b g₀.val.realElement) ∈ L.nhdOne
      rw [hqg, inv_mul_cancel]
      simpa only [map_one, Units.val_one] using L.one_mem_nhdOne
    · intro g hg
      have hsrc : (e g).val ∈ ((S).expChart (e g₀).val).source := by
        refine ⟨Set.mem_univ _, ?_⟩
        change ((S).toUnits ((e g₀).val⁻¹ * (e g).val) : M) ∈ L.nhdOne
        rw [← hqg]
        exact hg
      have hchart : (S).expChart (e g₀).val (e g).val = ψ (b g.val.realElement) := by
        change subspaceProj (S).lieAlgebra.toSubmodule
          ((expPartialHomeomorph M).symm ((S).toUnits ((e g₀).val⁻¹ * (e g).val))) = _
        unfold ψ
        rw [hqg]
      have he := ((S).expChart (e g₀).val).left_inv hsrc
      rw [hchart, (S).expChart_symm_apply] at he
      exact congrArg f he.symm
  have hFcompact : HasCompactSupport F :=
    hc.comp_homeomorph (normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)).toHomeomorph
  refine ⟨TestFunction.ofNormOne_coefficientCharacter D C ρ hirr hχ F hFsmooth hFcompact, ?_⟩
  intro g
  change F g = _
  simp only [TestFunction.ofNormOne_coefficientCharacter, TestFunction.ofNormOne_apply]

end Langlands.RealReductive.Bridge
