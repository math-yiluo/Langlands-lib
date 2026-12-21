import Langlands.Endoscopy.GenericIntertwining.ProductLeviFirstFactor
import Langlands.Topology.CompactOpen.OpenSubgroup
import Langlands.Representation.Shahidi.IntertwiningConvergenceProof
import Langlands.Representation.Smooth.Transfer.PullbackProof
import Langlands.HarmonicAnalysis.SmoothWeakFubini
import Mathlib.Analysis.Meromorphic.Order

/-! # Normalized intertwining on the first factor of a product Levi -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Filter MeasureTheory Aubert.General HarmonicAnalysis.SmoothWeakIntegral
open scoped TensorProduct _root_.Topology

universe u v u₁ u₂ w₁ w₂ m

set_option maxHeartbeats 1600000 in
/-- Under the product identifications the normalized operator at zero acts on
just the first tensor factor. -/
theorem ProductLevi.firstNormalized :
    ProductLevi.FirstNormalizedStatement.{u, v, u₁, u₂, w₁, w₂, m} := by
  intro G _ _ _ _ Q L U D S T w e hM V _ _ π hπ H₁ H₂ _ _ _ _ _ _ _ _ θ P₁ P₁' P₂ _ _ _
    W₁ W₂ _ _ _ _ σ₁ σ₁' σ₂ X Y J J₁ M₁ _ _ ρ₁ ι₁ N₁ N₁' w₁ _ _ ν₁ ν κ r s Ω hΩ hs h0 hr H
  -- The smooth dual of this restriction tests the integral on `L`.
  let ρL : ℂ → Representation ℂ (S.M.subgroupOf L) V := fun z =>
    (π z).comp (subgroupOfContinuousEquiv S.levi_le).toMonoidHom
  let _ := D.closedLevi.locallyCompactSpace
  have hML : IsClosed (S.M.subgroupOf L : Set L) := hM.preimage continuous_subtype_val
  let _ := hML.locallyCompactSpace
  have hcof := openSubgroupContainsCompactOpen (S.M.subgroupOf L)
  -- Fixing the second coordinate gives the same map for every parameter.
  let insertRight (c : W₂) : W₁ →ₗ[ℂ] V :=
    (X 0).carrier.symm.toLinearMap ∘ₗ (TensorProduct.mk ℂ W₁ W₂).flip c
  -- Compare the two Weyl integrals near `s`.
  have hpt : ∀ᶠ z in 𝓝[≠] s, ∀ (f : Induction.SmoothFunctions P₁ (σ₁ z))
      (g₂ : Induction.SmoothFunctions P₂ σ₂),
      J z ((X z).equiv (f ⊗ₜ[ℂ] g₂)) = (Y z).equiv (J₁ z f ⊗ₜ[ℂ] g₂) := by
    filter_upwards [H.inner, H.factor, hr] with z hin hfac hrz
    intro f g₂
    apply Subtype.ext
    apply Subtype.ext
    funext l
    set φ := (X z).equiv (f ⊗ₜ[ℂ] g₂) with hφ
    -- Right translation reduces evaluation at `l` to the integral at the identity.
    have h1 := hin ((S.inside (Refinement.family S π hπ z)).representation l φ)
    rw [(J z).isIntertwining] at h1
    obtain ⟨F, hF, hFI⟩ := h1
    have hv : ((T.inside (SmoothRep.pullback e (Refinement.family S π hπ z))).representation l
        (J z φ)).1.1 1 = (J z φ).1.1 l := by
      change (J z φ).1.1 (1 * l) = _
      rw [one_mul]
    rw [hv] at hFI
    -- Carry the first-factor integral across the quotient equivalence.
    obtain ⟨F₁, hF₁, hF₁I⟩ := hfac f (θ l).1
    let c : W₂ := Induction.eval P₂ σ₂ g₂ (θ l).2
    let τ := insertRight c
    have hτ : ∀ (x : M₁) (b : W₁), τ (ρ₁ z x b) = ρL z (ι₁ x) (τ b) := by
      have hc (b : W₁) : (X z).carrier (τ b) = b ⊗ₜ[ℂ] c := by
        change (X z).carrier ((X 0).carrier.symm (b ⊗ₜ[ℂ] c)) = _
        rw [← (H.carrier z _).1, LinearEquiv.apply_symm_apply]
      intro x b
      apply (X z).carrier.injective
      rw [hc, show (X z).carrier (ρL z (ι₁ x) (τ b)) = _ from H.levi z x (τ b),
        hc, TensorProduct.map_tmul, LinearMap.id_apply]
    have h2 : HasIntegral (ρL z) ν (fun y => τ (F₁ (κ.symm y)))
        (τ (r z • Induction.eval P₁' (σ₁' z) (J₁ z f) (θ l).1)) :=
      (hasIntegral_measurePreserving_equiv_iff κ H.measure _ _).mpr (by
        simpa only [MeasurableEquiv.symm_apply_apply] using
          HasIntegral.map_of_openSubgroup hF₁I ι₁ H.continuous τ ⊤ (fun x _ b => hτ x b))
    have hFeq : F = fun q => τ (F₁ (κ.symm q)) := by
      funext q
      refine Quotient.ind (motive := fun q => F q = τ (F₁ (κ.symm q))) (fun y => ?_) q
      obtain ⟨y₁, hy₁⟩ := H.radical y
      have hκ : κ.symm (Quotient.mk _ y) = Quotient.mk _ y₁ := by
        rw [← H.quotient y y₁ hy₁, κ.symm_apply_apply]
      rw [hF, hκ, hF₁]
      change (φ.1.1 (w⁻¹ * (y : L) * 1 * l)) = (X 0).carrier.symm
        (Induction.eval P₁ (σ₁ z) f (w₁⁻¹ * (y₁ : H₁) * (θ l).1) ⊗ₜ[ℂ] c)
      rw [hφ, equiv_tmul_eval, (H.carrier z _).1]
      congr 2
      · simp [map_mul, map_inv, H.representative, hy₁, mul_assoc]
      · simp [map_mul, map_inv, H.representative, hy₁, c]
    rw [hFeq] at hFI
    have hY : τ (Induction.eval P₁' (σ₁' z) (J₁ z f) (θ l).1) =
        ((Y z).equiv (J₁ z f ⊗ₜ[ℂ] g₂)).1.1 l := by
      rw [equiv_tmul_eval, (H.carrier z _).2]
      rfl
    have hρ : IsSmooth (ρL z) :=
      Langlands.isSmooth_comp (subgroupOfContinuousEquiv S.levi_le).toMonoidHom
        (subgroupOfContinuousEquiv S.levi_le).continuous (hπ z)
    have key := hFI.unique hcof hρ h2
    rw [map_smul, hY] at key
    exact smul_right_injective V hrz key
  -- By linearity it remains to continue each pure tensor to zero.
  intro t
  have hX0 : ∀ u, (X 0).equiv u = (X 0).equiv.toLinearEquiv u := fun _ => rfl
  have hY0 : ∀ u, (Y 0).equiv u = (Y 0).equiv.toLinearEquiv u := fun _ => rfl
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ =>
    rw [hX0, hY0, map_add, map_add, map_add, ← hX0, ← hX0, h₁, h₂, map_add, ← hY0, ← hY0]
  | tmul f₀ g₂ =>
    obtain ⟨f, hf0, hreg⟩ := H.regular f₀ g₂
    subst hf0
    apply Subtype.ext
    apply Subtype.ext
    funext l
    rw [← sub_eq_zero]
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro ℓ
    let ℓ₁ : Module.Dual ℂ W₁ := ℓ ∘ₗ insertRight (Induction.eval P₂ σ₂ g₂ (θ l).2)
    have hr' := hreg l ℓ (θ l).1 ℓ₁
    dsimp only at hr'
    obtain ⟨ha, hb, hca, hcb⟩ := hr'
    set a := fun z => ℓ ((J z ((X z).equiv (f z ⊗ₜ[ℂ] g₂))).1.1 l) with ha_def
    set b := fun z => ℓ₁ (Induction.eval P₁' (σ₁' z) (J₁ z (f z)) (θ l).1) with hb_def
    have hbY : ∀ z, b z = ℓ (((Y z).equiv (J₁ z (f z) ⊗ₜ[ℂ] g₂)).1.1 l) := by
      intro z
      rw [hb_def, equiv_tmul_eval, (H.carrier z _).2]
      rfl
    have hab : ∀ᶠ z in 𝓝[≠] s, (a - b) z = 0 := by
      filter_upwards [hpt] with z hz
      rw [Pi.sub_apply, hbY, ha_def]
      dsimp only
      rw [hz, sub_self]
    have htop0 := MeromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected (ha.sub hb) hΩ hs h0
      (meromorphicOrderAt_eq_top_iff.mpr hab)
    have hval : (a - b) 0 = 0 :=
      tendsto_nhds_unique_of_eventuallyEq (hca.sub hcb).continuousWithinAt tendsto_const_nhds
        (meromorphicOrderAt_eq_top_iff.mp htop0)
    rw [Pi.sub_apply, hbY, ha_def, sub_eq_zero] at hval
    rw [map_sub, sub_eq_zero]
    exact hval

end Langlands.Endoscopy.GenericIntertwining
