import Langlands.Endoscopy.CentralPullbackProduct

/-! # The sign of the central multiplier under circle inversion -/

noncomputable section

namespace Langlands.Endoscopy.RationalPullback.Central.Product

open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula

universe u

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (Λ : Subgroup H)

/-- At the twisted point the weight is `z²` and the phase is `z⁻¹`. -/
theorem twisted_coordinates (z : Circle) (h : H) (q : LeftQuotient Λ) :
    multiplier (datum Λ) (chart Λ) (z, h) q = z ∧
    base Λ (twisted (datum Λ) (chart Λ) (z, h) q) = rightTranslate Λ h q := by
  induction q using Quotient.inductionOn with
  | h k =>
    refine ⟨?_, rfl⟩
    change (((1 * z)⁻¹)⁻¹)^2 * (1 * z)⁻¹ = z
    simp [pow_two, mul_assoc]

variable [MeasurableSpace (LeftQuotient Λ)] (ν : Measure (LeftQuotient Λ))
  (hν : ∀ h, MeasurePreserving (rightTranslate Λ h) ν ν)

/-- Translation is onto since translation by the inverse gives a preimage. -/
private def translateOp (h : H) : UnitaryOp ν := by
  refine LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ ℂ (rightTranslate Λ h) (hν h)) ?_
  intro v
  refine ⟨quotientRightRegular Λ ν hν h⁻¹ v, ?_⟩
  change (quotientRightRegular Λ ν hν h * quotientRightRegular Λ ν hν h⁻¹) v = v
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

/-- The circle scales the right regular action of the second factor. -/
private def productOp (x : Circle × H) : UnitaryOp ν where
  toLinearEquiv := Circle.toUnits x.1 • (translateOp Λ ν hν x.2).toLinearEquiv
  norm_map' v := by
    change ‖(x.1 : ℂ) • translateOp Λ ν hν x.2 v‖ = ‖v‖
    rw [norm_smul, Circle.norm_coe, one_mul, LinearIsometryEquiv.norm_map]

private theorem productOp_coeFn (z : Circle) (h : H) (v : Lp ℂ 2 ν) :
    (productOp Λ ν hν (z, h) v : LeftQuotient Λ → ℂ) =ᵐ[ν]
      fun q => (z : ℂ) * v (rightTranslate Λ h q) := by
  refine (Lp.coeFn_smul (z : ℂ) (quotientRightRegular Λ ν hν h v)).trans ?_
  filter_upwards [quotientRightRegular_coeFn Λ ν hν h v] with q hq
  exact congrArg ((z : ℂ) * ·) hq

/-- The twisted and ordinary actions admit the same unitary realization. -/
theorem product : ProductStatement.{u} := by
  intro H _ _ _ Λ _ _ _ _ ν hν
  refine ⟨?_, twisted_coordinates Λ, productOp Λ ν hν, fun _ => productOp Λ ν hν,
    ⟨?_, ?_⟩, fun _ z h v => ⟨rfl, productOp_coeFn Λ ν hν z h v⟩⟩
  · intro heq
    exact Circle.neg_ne_self 1 (DFunLike.congr_fun heq (centralPoint (-1)))
  · rintro ⟨z, h⟩ v
    refine (productOp_coeFn Λ ν hν z h v).trans (Filter.Eventually.of_forall ?_)
    intro q
    induction q using Quotient.inductionOn with
    | h k =>
      change (z : ℂ) * v (rightTranslate Λ h _) = ((1 * z : Circle) : ℂ) * v _
      rw [one_mul]
      rfl
  · rintro _ ⟨z, h⟩ v
    refine (productOp_coeFn Λ ν hν z h v).trans (Filter.Eventually.of_forall ?_)
    intro q
    obtain ⟨hm, hb⟩ := twisted_coordinates Λ z h q
    simp only [hm, hb]
    rfl

end Langlands.Endoscopy.RationalPullback.Central.Product
