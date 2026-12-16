import Langlands.Endoscopy.LocalDuality.FiniteRecovery
import Langlands.GroupScheme.SimplyConnected.LocalCocycleVanishingProof

/-! # Finite recovery and vanishing of continuous cocycles -/

namespace Langlands.Endoscopy.LocalDuality

open _root_.AlgebraicGeometry Langlands.GroupScheme TwistedConjugacy
open GaloisPointComparison GaloisCocycleFiniteRecovery
open scoped CategoryTheory.MonObj _root_.Topology

universe u v

/-- The cocycle identity propagates triviality near one to constancy near every point. -/
private theorem locallyConstant_iff_unitFiber {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] {A : Type v} [Group A] [MulDistribMulAction Γ A]
    (c : TwistedConjugacy.Cocycle Γ A) :
    IsLocallyConstant c.val ↔ {σ | c.val σ = 1} ∈ 𝓝 1 := by
  constructor
  · intro h
    apply (h.isOpen_fiber 1).mem_nhds
    change c.val 1 = 1
    apply mul_left_cancel (a := c.val 1)
    simpa only [one_mul, one_smul, mul_one] using (c.property 1 1).symm
  · intro h
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ => ?_
    have hcont : Continuous (fun τ : Γ => σ⁻¹ * τ) := continuous_const.mul continuous_id
    have ht : Filter.Tendsto (fun τ => σ⁻¹ * τ) (𝓝 σ) (𝓝 1) := by
      simpa only [inv_mul_cancel] using hcont.tendsto σ
    have he : ∀ᶠ τ in 𝓝 σ, c.val (σ⁻¹ * τ) = 1 := ht h
    refine he.mono fun τ hτ => ?_
    simpa only [mul_inv_cancel_left, hτ, smul_one, mul_one] using c.property σ (σ⁻¹ * τ)

/-- A continuous cocycle is finite in rational coordinates and comes from actual
scheme cocycle values on a finite Galois cover, and each condition suffices. -/
theorem continuousFiniteRecovery : ContinuousFiniteRecoveryStatement.{u} := by
  intro F K _ _ _ _ G _ c
  constructor
  · rw [locallyConstant_iff_unitFiber, krullTopology_mem_nhds_one_iff, IsFiniteGaloisCocycle]
    refine Iff.trans ?_ (and_iff_right ?_).symm
    · simp only [Set.subset_def, SetLike.mem_coe, Set.mem_ofPred_eq, MulEquiv.map_eq_one_iff]
    · intro σ τ
      apply (baseChangeCoeffEquiv F K G).injective
      simp only [map_mul, baseChangeCoeffEquiv_rationalConjugate, MulEquiv.apply_symm_apply]
      exact c.property σ τ
  · constructor
    · intro h
      have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
      obtain ⟨E, hE⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).mp
        ((locallyConstant_iff_unitFiber c).mp h)
      have htriv : ∀ σ ∈ E.fixingSubgroup, c.val σ = 1 := fun _ hσ => hE hσ
      refine ⟨E, GaloisCocycle.ofValues _ (value_mul G c.val c.property E.1 htriv), fun σ => ?_⟩
      rw [GaloisCocycle.value_ofValues]
      exact extend_value G c.val c.property E.1 htriv σ
    · rintro ⟨E, ξ, hξ⟩
      rw [← funext hξ]
      exact (IsLocallyConstant.of_discrete (fun τ : E ≃ₐ[F] E =>
        GaloisPoint.relativeExtend F E K G (GaloisCocycle.value ξ τ))).comp_continuous
          (InfiniteGalois.restrictNormalHom_continuous E.1)

/-- Extend the trivializing point from the finite Galois cover to the original field. -/
theorem simplyConnectedH1 : SimplyConnectedH1Statement.{u} := by
  intro F _ _ _ _ K _ _ _ G _ hG c hc
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨E, ξ, hξ⟩ := (continuousFiniteRecovery F K G c).2.mp hc
  obtain ⟨f, hf⟩ := (GaloisCocycle.isTrivial_iff ξ).mp
    (localSimplyConnectedCocycleVanishing F G hG E ξ)
  apply Quotient.sound
  refine ⟨GaloisPoint.relativeExtend F E K G f, fun σ => ?_⟩
  change 1 = (GaloisPoint.relativeExtend F E K G f)⁻¹ * c.val σ *
    GaloisPoint.conjugate F K G σ (GaloisPoint.relativeExtend F E K G f)
  rw [← hξ σ, hf, map_mul, map_inv, GaloisPoint.relativeExtend_conjugate,
    inv_mul_cancel_left, inv_mul_cancel]

/-- The two finite criteria for continuity and local simply connected vanishing. -/
theorem localCocycleComparison : LocalCocycleComparisonStatement.{u} :=
  ⟨continuousFiniteRecovery, simplyConnectedH1⟩

end Langlands.Endoscopy.LocalDuality
