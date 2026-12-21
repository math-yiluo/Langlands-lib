import Langlands.Endoscopy.GenericIntertwining.ProductLeviSecondFactor
import Langlands.Representation.Plancherel.StandardIntertwiningIntegral
import Langlands.Representation.Shahidi.IntertwiningConvergenceProof
import Langlands.Representation.Smooth.Transfer.PullbackProof
import Langlands.HarmonicAnalysis.SmoothWeakFubini
import Mathlib.Analysis.Meromorphic.Order

/-! # Normalized intertwining on the second factor of a product Levi -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Filter MeasureTheory Aubert.General HarmonicAnalysis.SmoothWeakIntegral
open scoped TensorProduct _root_.Topology

universe u v u₁ u₂ w₁ w₂ m

/-- Propagate equality of a punctured germ to the values at a regular parameter. -/
private theorem eq_at_zero_of_meromorphic_germ {a b : ℂ → ℂ} {Ω : Set ℂ} {s : ℂ}
    (hΩ : IsPreconnected Ω) (hs : s ∈ Ω) (h0 : 0 ∈ Ω)
    (ha : MeromorphicOn a Ω) (hb : MeromorphicOn b Ω)
    (hca : ContinuousAt a 0) (hcb : ContinuousAt b 0) (h : a =ᶠ[𝓝[≠] s] b) :
    a 0 = b 0 := by
  have hs' : meromorphicOrderAt (a - b) s = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (h.mono fun _ hz => sub_eq_zero.mpr hz)
  have h0' := (ha.sub hb).meromorphicOrderAt_eq_top_of_isPreconnected hΩ hs h0 hs'
  have hne : a =ᶠ[𝓝[≠] 0] b :=
    (meromorphicOrderAt_eq_top_iff.mp h0').mono fun _ hz => sub_eq_zero.mp hz
  exact ((hca.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hcb).mp hne).eq_of_nhds

set_option maxHeartbeats 1600000 in
/-- The inner operator at zero fixes the first tensor factor and acts by `J₂ 0`
on the second under the source and target product identifications. -/
theorem ProductLevi.secondNormalized :
    ProductLevi.SecondNormalizedStatement.{u, v, u₁, u₂, w₁, w₂, m} := by
  intro G _ _ _ _ Q L U D S T w e hM V _ _ π hπ H₁ H₂ _ _ _ _ _ _ _ _ θ P₁ P₂ P₂' _ _ _
    W₁ W₂ _ _ _ _ σ₁ σ₂ σ₂' X Y J J₂ M₂ _ _ ρ₂ ι₂ N₂ N₂' w₂ _ _ ν₂ ν κ r s Ω hΩ hs h0 hr H t
  -- It suffices to compare evaluations on a pure tensor.
  suffices (J 0).toLinearMap ∘ₗ (X 0).equiv.toLinearEquiv.toLinearMap =
      (Y 0).equiv.toLinearEquiv.toLinearMap ∘ₗ TensorProduct.map LinearMap.id (J₂ 0) from
    LinearMap.congr_fun this t
  apply TensorProduct.ext'
  intro f₁ g₀
  obtain ⟨g, hg0, hreg⟩ := H.regular f₁ g₀
  subst hg0
  change J 0 ((X 0).equiv (f₁ ⊗ₜ[ℂ] g 0)) = (Y 0).equiv (f₁ ⊗ₜ[ℂ] J₂ 0 (g 0))
  apply Subtype.ext
  apply Subtype.ext
  funext l
  let τ : W₂ →ₗ[ℂ] V := (X 0).carrier.symm.toLinearMap ∘ₗ
    TensorProduct.mk ℂ W₁ W₂ (Induction.eval P₁ σ₁ f₁ (θ l).1)
  have hY (z : ℂ) : ((Y z).equiv (f₁ ⊗ₜ[ℂ] J₂ z (g z))).1.1 l =
      τ (Induction.eval P₂' (σ₂' z) (J₂ z (g z)) (θ l).2) := by
    rw [equiv_tmul_eval, (H.carrier z _).2]
    rfl
  -- Test at the fixed point against an algebraic dual functional and its pullback along τ.
  refine Eq.trans ?_ (hY 0).symm
  apply Module.eval_apply_injective ℂ (V := V)
  apply LinearMap.ext
  intro ℓ
  obtain ⟨ha, hb, hca, hcb⟩ := hreg l ℓ (θ l).2 (ℓ ∘ₗ τ)
  refine eq_at_zero_of_meromorphic_germ hΩ hs h0 ha hb hca hcb ?_
  filter_upwards [H.inner, H.factor, hr] with z hin hfac hrz
  change ℓ ((J z ((X z).equiv (f₁ ⊗ₜ[ℂ] g z))).1.1 l) =
    ℓ (τ (Induction.eval P₂' (σ₂' z) (J₂ z (g z)) (θ l).2))
  apply congrArg ℓ
  -- Translate on L so that the integral at 1 computes the value at l.
  let ρL := (π z).comp (subgroupOfContinuousEquiv S.levi_le).toMonoidHom
  set φ := (X z).equiv (f₁ ⊗ₜ[ℂ] g z) with hφ
  have h1 := hin ((S.inside (Refinement.family S π hπ z)).representation l φ)
  rw [(J z).isIntertwining] at h1
  have hv : ((T.inside (SmoothRep.pullback e (Refinement.family S π hπ z))).representation l
      (J z φ)).1.1 1 = (J z φ).1.1 l := by
    change (J z φ).1.1 (1 * l) = _
    rw [one_mul]
  rw [hv] at h1
  -- Transport the second Weyl integral using equivariance of τ and the specified measures.
  obtain ⟨F₂, hF₂, hF₂I⟩ := hfac (g z) (θ l).2
  have hτ (x : M₂) (b : W₂) : τ (ρ₂ z x b) = ρL (ι₂ x) (τ b) := by
    have hc (c : W₂) : (X z).carrier (τ c) = Induction.eval P₁ σ₁ f₁ (θ l).1 ⊗ₜ[ℂ] c := by
      change (X z).carrier ((X 0).carrier.symm _) = _
      rw [← (H.carrier z _).1]
      exact (X z).carrier.apply_symm_apply _
    apply (X z).carrier.injective
    refine (hc _).trans (Eq.trans ?_ (H.levi z x (τ b)).symm)
    rw [hc, TensorProduct.map_tmul, LinearMap.id_apply]
  have h2 : HasIntegral ρL ν (fun y => τ (F₂ (κ.symm y)))
      (τ (r z • Induction.eval P₂' (σ₂' z) (J₂ z (g z)) (θ l).2)) :=
    (hasIntegral_measurePreserving_equiv_iff κ H.measure _ _).mpr (by
      simpa only [MeasurableEquiv.symm_apply_apply] using
        HasIntegral.map_of_openSubgroup hF₂I ι₂ H.continuous τ ⊤ (fun x _ b => hτ x b))
  -- On representatives the first coordinate is constant throughout the integral.
  have hI : HasIntegral ρL ν (fun y => τ (F₂ (κ.symm y))) (r z • (J z φ).1.1 l) := by
    refine (hasWeylIntegral_iff_of_formula _ ?_).mp h1
    intro y
    obtain ⟨y₂, hy₂⟩ := H.radical y
    have hκ : κ.symm (Quotient.mk _ y) = Quotient.mk _ y₂ := by
      rw [← H.quotient y y₂ hy₂, κ.symm_apply_apply]
    rw [hκ, hF₂]
    change (X 0).carrier.symm _ = φ.1.1 (w⁻¹ * (y : L) * 1 * l)
    rw [hφ, equiv_tmul_eval, (H.carrier z _).1]
    congr 2
    simp [map_mul, map_inv, H.representative, hy₂]
  -- Uniqueness in the smooth dual gives equality before cancelling the common scalar.
  let : LocallyCompactSpace L := D.closedLevi.locallyCompactSpace
  have hML : IsClosed (S.M.subgroupOf L : Set L) := hM.preimage continuous_subtype_val
  have hsmooth : IsSmooth ρL := Langlands.isSmooth_comp
    (subgroupOfContinuousEquiv S.levi_le).toMonoidHom
    (subgroupOfContinuousEquiv S.levi_le).continuous (hπ z)
  rw [map_smul] at h2
  exact smul_right_injective V hrz
    (hI.unique (Plancherel.StandardIntertwining.compactCofinal hML) hsmooth h2)

end Langlands.Endoscopy.GenericIntertwining
