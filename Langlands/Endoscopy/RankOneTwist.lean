import Langlands.Endoscopy.GLTwist
import Langlands.TraceFormula.TwistedOrbital
import Mathlib.LinearAlgebra.Complex.Module

/-! # Twisted centralizers in rank one -/

noncomputable section
namespace Langlands.Endoscopy
open TraceFormula BaseChange Shimura.KottwitzDual
universe u v
variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
  (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1)

/-- Product of the determinant and its image under the coefficient automorphism. -/
def rankOneNorm : GeneralLinear 1 E →* Eˣ :=
  GeneralLinear.determinant * (Units.map σ.toMonoidHom).comp GeneralLinear.determinant

theorem rankOneNorm_val (x : GeneralLinear 1 E) :
    (rankOneNorm σ x).val = x 0 0 * σ (x 0 0) := by
  change x.val.det * σ x.val.det = _
  rw [Matrix.det_fin_one]

private theorem det_injective_one :
    Function.Injective (GeneralLinear.determinant : GeneralLinear 1 E →* Eˣ) := by
  intro g k h
  have e : g.val.det = k.val.det := congrArg Units.val h
  rw [Matrix.det_fin_one, Matrix.det_fin_one] at e
  ext i j
  fin_cases i
  fin_cases j
  exact e

theorem det_twistedConj_one (x δ : GeneralLinear 1 E) :
    GeneralLinear.determinant (twistedConj (glTwist σ 1 hσ) x δ) =
    GeneralLinear.determinant δ * (rankOneNorm σ x)⁻¹ := by
  have he : GeneralLinear.determinant (entrywiseAut σ 1 x) =
      Units.map σ.toMonoidHom (GeneralLinear.determinant x) := by
    apply Units.ext
    change (entrywiseAut σ 1 x).val.det = σ x.val.det
    rw [Matrix.det_fin_one, Matrix.det_fin_one]
    exact entrywiseAut_apply_apply σ x 0 0
  have ht : GeneralLinear.determinant (glTwist σ 1 hσ x) =
      (GeneralLinear.determinant (entrywiseAut σ 1 x))⁻¹ := det_twist 1 E _
  rw [twistedConj_apply, map_mul, map_mul, map_inv, ht, he]
  simp only [rankOneNorm, MonoidHom.mul_apply, MonoidHom.comp_apply, mul_inv_rev]
  rw [mul_comm _ (GeneralLinear.determinant δ), mul_assoc, mul_comm (GeneralLinear.determinant x)⁻¹]

theorem twistedCentralizer_one (δ : GeneralLinear 1 E) :
    twistedCentralizer (glTwist σ 1 hσ) δ = (rankOneNorm σ).ker := by
  ext x
  change twistedConj (glTwist σ 1 hσ) x δ = δ ↔ rankOneNorm σ x = 1
  rw [← det_injective_one.eq_iff, det_twistedConj_one, mul_eq_left, inv_eq_one]

theorem mem_split_twistedCentralizer_one (δ x : GeneralLinear 1 E) :
    x ∈ twistedCentralizer (glTwist (1 : E ≃ₐ[F] E) 1 (one_mul _)) δ ↔ (x 0 0)^2 = 1 := by
  rw [twistedCentralizer_one, MonoidHom.mem_ker, Units.ext_iff, rankOneNorm_val, pow_two]
  rfl

theorem mem_complex_twistedCentralizer_one (δ x : GeneralLinear 1 ℂ) :
    x ∈ twistedCentralizer (glTwist Complex.conjAe 1 (by ext z; exact star_star z)) δ ↔
    Complex.normSq (x 0 0) = 1 := by
  rw [twistedCentralizer_one, MonoidHom.mem_ker, Units.ext_iff, rankOneNorm_val,
    Complex.conjAe_coe, Complex.mul_conj, Units.val_one, Complex.ofReal_eq_one]

end Langlands.Endoscopy
