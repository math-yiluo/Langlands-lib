import Langlands.Endoscopy.RationalPullbackStatement

/-! # Rational pullback laws on invariant functions and on the left quotient -/

noncomputable section

namespace Langlands.Endoscopy.RationalPullback

open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula

universe u

/-- Evaluation after removing the rational factor from the argument. -/
theorem action_apply {G : Type u} [Group G] (Γ : Subgroup G) (θ : G ≃* G)
    (hθ : ∀ x : G, θ x ∈ Γ ↔ x ∈ Γ) (ω : G →* Circle) (hω : ∀ x ∈ Γ, ω x = 1)
    (d : Γ) (a : G) (φ : Functions Γ) (g : G) :
    (action Γ θ hθ ω hω d a φ).val g =
      (ω (θ.symm (g * a)) : ℂ) * φ.val (θ.symm (g * a)) := by
  have hk : θ.symm d.val⁻¹ ∈ Γ := (hθ _).mp (by
    rw [θ.apply_symm_apply]
    exact Γ.inv_mem d.property)
  have hinv (t : G) : φ.val (θ.symm d.val⁻¹ * t) = φ.val t := φ.property ⟨_, hk⟩ t
  change (ω (argument Γ θ d a g) : ℂ) * φ.val (argument Γ θ d a g) = _
  rw [argument, mul_assoc, map_mul, map_mul ω, hω _ hk, one_mul, hinv]

/-- Rational independence, covariance, central transport and the ordinary case. -/
theorem pointwise : PointwiseStatement.{u} := by
  intro G _ Γ θ hθ ω hω d a
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e
    apply LinearMap.ext
    intro φ
    apply Subtype.ext
    funext g
    rw [action_apply, action_apply]
  · intro x y φ
    apply Subtype.ext
    funext g
    change (action Γ θ hθ ω hω d (x * a * θ y) φ).val g =
      (ω y : ℂ) * (action Γ θ hθ ω hω d a (rightAction Γ y φ)).val (g * x)
    have he : θ.symm (g * (x * a * θ y)) = θ.symm (g * x * a) * y := by
      rw [← mul_assoc, ← mul_assoc, map_mul, θ.symm_apply_apply]
    rw [action_apply, action_apply, he, map_mul ω, Circle.coe_mul]
    rw [mul_comm _ (ω y : ℂ), mul_assoc]
    rfl
  · intro A _ χ φ hφ
    have transport (z : A) (g : G) :
        (action Γ θ hθ ω hω d a φ).val (θ z.val * g) =
          ((χ z * ω z.val : Circle) : ℂ) * (action Γ θ hθ ω hω d a φ).val g := by
      rw [action_apply, action_apply, mul_assoc, map_mul, θ.symm_apply_apply,
        map_mul ω, hφ, Circle.coe_mul, Circle.coe_mul]
      ac_rfl
    refine ⟨transport, ?_⟩
    intro hA hχ z g
    let w : A := ⟨θ.symm z.val, (hA _).mp (by rw [θ.apply_symm_apply]; exact z.property)⟩
    have hw : θ w.val = z.val := θ.apply_symm_apply _
    have hcw : χ z = χ w * ω w.val := by
      rw [← hχ w]
      exact congrArg χ (Subtype.ext hw.symm)
    rw [hcw, ← transport, hw]
  · apply LinearMap.ext
    intro φ
    apply Subtype.ext
    funext g
    exact (action_apply Γ (MulEquiv.refl G) (fun _ => Iff.rfl) 1 (fun _ _ => rfl)
      d a φ g).trans (one_mul (φ.val (g * a)))

/-- Pull the representative identity back along the inverse automorphism and
then the right translation. Only the weighted case needs a Borel structure. -/
theorem l2Comparison : L2ComparisonStatement.{u} := by
  intro G _ _ _ Γ θ hθ _ ν hR hI d a φ v hv
  have compare (ω : G →* Circle) (hω : ∀ x ∈ Γ, ω x = 1) (w : Lp ℂ 2 ν)
      (hw : (fun q => (quotientUnitaryWeight Γ ω hω q : ℂ) * onQuotient Γ φ q) =ᵐ[ν]
        (w : LeftQuotient Γ → ℂ)) :
      onQuotient Γ (action Γ θ.toMulEquiv hθ ω hω d a φ) =ᵐ[ν]
        (quotientRightRegular Γ ν hR a (twistOperator Γ θ hθ ν hI w) : LeftQuotient Γ → ℂ) := by
    have hi := (hI.quasiMeasurePreserving.ae_eq_comp hw).trans
      (twistOperator_coeFn Γ θ hθ ν hI w).symm
    have hr := ((hR a).quasiMeasurePreserving.ae_eq_comp hi).trans
      (quotientRightRegular_coeFn Γ ν hR a (twistOperator Γ θ hθ ν hI w)).symm
    refine Filter.EventuallyEq.trans (Filter.Eventually.of_forall ?_) hr
    intro q
    induction q using Quotient.inductionOn with
    | h g => exact action_apply Γ θ.toMulEquiv hθ ω hω d a φ g
  constructor
  · apply compare 1 (fun _ _ => rfl) v
    refine Filter.EventuallyEq.trans ?_ hv
    refine Filter.Eventually.of_forall fun q => ?_
    induction q using Quotient.inductionOn with
    | h g => exact one_mul (φ.val g)
  · intro _ ω hω hc
    apply compare ω hω (quotientCharacterMultiplier Γ ω hω ν hc v)
    refine Filter.EventuallyEq.trans ?_ (quotientCharacterMultiplier_coeFn Γ ω hω ν hc v).symm
    filter_upwards [hv] with q hq
    exact congrArg ((quotientUnitaryWeight Γ ω hω q : ℂ) * ·) hq

/-- The rational pullback laws, including the two comparisons on `L²`. -/
theorem rationalPullback : RationalPullbackStatement.{u} :=
  ⟨pointwise, l2Comparison⟩

end Langlands.Endoscopy.RationalPullback
