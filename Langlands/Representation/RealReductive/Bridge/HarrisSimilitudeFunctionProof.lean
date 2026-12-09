import Langlands.Representation.RealReductive.Bridge.HarrisSimilitude

/-! # Smoothness in the linear coordinates of the Harris similitude group -/

noncomputable section

open Langlands.Shimura Langlands.LinearLieGroup
open scoped TensorProduct Manifold ContDiff

namespace Langlands.RealReductive.Bridge

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

set_option autoImplicit false
set_option quotPrecheck false

local notation "B" => (ℝ ⊗[ℚ] A)
local notation "S" => SimilitudeAmbient A
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points D.rationalInvolution ℝ
local notation "R" => harrisSimilitude D C

set_option maxHeartbeats 1200000 in
/-- Smoothness for the exponential charts implies smoothness in the real linear
coordinates of the underlying algebra element. -/
theorem harrisSimilitudeFunctionBridge : HarrisSimilitudeFunctionBridge D C := by
  let : Module.Finite ℚ A := D.finite_rat
  let := moduleNormedRing S
  let := moduleNormedAlgebra S
  have := moduleNormedRing_completeSpace S
  let := (R).rangeChartedSpace
  let := (R).expChartedSpace
  have := (R).lieGroup ∞
  intro f hf d c g₀
  let : TopologicalSpace B := moduleTopology ℝ B
  have : IsModuleTopology ℝ B := ⟨rfl⟩
  let := moduleNormedRing B
  let := moduleNormedAlgebra B
  let τ := (σ).baseChange ℝ
  obtain ⟨ℓ, hℓ⟩ := (Algebra.linearMap ℝ B).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr D.injective_algebraMap_real)
  have hmult (g : G) : ℓ (g.realElement * τ g.realElement) = (g.val.2 : ℝ) := by
    rw [show g.realElement * τ g.realElement = algebraMap ℝ B (g.val.2 : ℝ) from
      (τ.mem_similitudes_iff g.val).mp g.property]
    exact LinearMap.congr_fun hℓ _
  let U (g : G) : S := ((R).toUnits g : S)
  let p (y : Fin d → ℝ) : S :=
    (c.symm y, ℓ (c.symm y * τ (c.symm y)))
  have hp (g : G) : p (c g.realElement) = U g := by
    change (c.symm (c g.realElement), ℓ (c.symm (c g.realElement) * τ (c.symm (c g.realElement)))) =
      (g.realElement, (g.val.2 : ℝ))
    rw [c.symm_apply_apply, hmult]
  have hc : ContDiff ℝ ∞ c.symm :=
    c.symm.toLinearMap.toContinuousLinearMap.contDiff
  have hτ : ContDiff ℝ ∞ τ :=
    τ.linear.toContinuousLinearMap.contDiff
  let pair : (B × ℝ) →L[ℝ] S :=
    (show (B × ℝ) →ₗ[ℝ] S from LinearMap.id).toContinuousLinearMap
  have hpSmooth : ContDiff ℝ ∞ p := by
    exact pair.contDiff.comp
      (hc.prodMk (ℓ.toContinuousLinearMap.contDiff.comp (hc.mul (hτ.comp hc))))
  let q (y : Fin d → ℝ) : S := U g₀⁻¹ * p y
  have hq : ContDiff ℝ ∞ q := contDiff_const.mul hpSmooth
  have hqg (g : G) : q (c g.realElement) = U (g₀⁻¹ * g) := by
    change U g₀⁻¹ * p (c g.realElement) = U (g₀⁻¹ * g)
    rw [hp]
    exact (congrArg (fun z : Sˣ => (z : S)) (map_mul (R).toUnits g₀⁻¹ g)).symm
  let L := (R).isExpLieAlgebra
  let Ω := q ⁻¹' L.nhdOne
  let ψ (y : Fin d → ℝ) : (R).lieAlgebra :=
    subspaceProj (R).lieAlgebra.toSubmodule ((expPartialHomeomorph S).symm (q y))
  have hψ : ContDiffOn ℝ ∞ ψ Ω :=
    (subspaceProj (R).lieAlgebra.toSubmodule).contDiff.comp_contDiffOn
      ((contDiffOn_expPartialHomeomorph_symm S).comp hq.contDiffOn
        (fun _ hy => L.nhdOne_subset_target hy))
  have hExp : ContMDiff 𝓘(ℝ, (R).lieAlgebra) 𝓘(ℝ, (R).lieAlgebra) ∞ (R).exp :=
    ((R).contMDiff_rangeEquiv_and_symm ∞).2.comp L.contMDiff_expG
  have hModel : ContDiff ℝ ∞ (fun X : (R).lieAlgebra => f (g₀ * (R).exp X)) :=
    (hf.comp (contMDiff_const.mul hExp)).contDiff
  refine ⟨Ω, fun y => f (g₀ * (R).exp (ψ y)), L.isOpen_nhdOne.preimage hq.continuous,
    ?_, hModel.comp_contDiffOn hψ, ?_⟩
  · change q (c g₀.realElement) ∈ L.nhdOne
    rw [hqg, inv_mul_cancel]
    change ((R).toUnits 1 : S) ∈ L.nhdOne
    simpa only [map_one, Units.val_one] using L.one_mem_nhdOne
  · intro g hg
    have hsrc : g ∈ ((R).expChart g₀).source := by
      refine ⟨Set.mem_univ _, ?_⟩
      change U (g₀⁻¹ * g) ∈ L.nhdOne
      rw [← hqg]
      exact hg
    have hchart : (R).expChart g₀ g = ψ (c g.realElement) := by
      change subspaceProj (R).lieAlgebra.toSubmodule
        ((expPartialHomeomorph S).symm (U (g₀⁻¹ * g))) = _
      unfold ψ
      rw [hqg]
    have he := ((R).expChart g₀).left_inv hsrc
    rw [hchart, (R).expChart_symm_apply] at he
    exact congrArg f he.symm

end Langlands.RealReductive.Bridge
