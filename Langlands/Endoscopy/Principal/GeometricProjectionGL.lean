import Langlands.Endoscopy.Principal.GeometricRepresentative
import Langlands.Endoscopy.RankOneTwist

/-! # Projection under the signed inverse transpose -/

namespace Langlands.Endoscopy.Principal

open BaseChange Shimura.KottwitzDual

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- A determinant-one conjugator has trivial image, as does its pinned translate. -/
theorem det_twisted_of_det_one (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) {n : ℕ}
    (x δ : GeneralLinear n E) (hx : GeneralLinear.determinant x = 1) :
    GeneralLinear.determinant (x⁻¹ * δ * glTwist σ n hσ x) = GeneralLinear.determinant δ := by
  have he : GeneralLinear.determinant (entrywiseAut σ n x) = 1 := by
    apply Units.ext
    change (entrywiseAut σ n x).val.det = (1 : E)
    have h : x.val.det = 1 := congrArg Units.val hx
    exact (RingHom.map_det (σ : E →+* E) x.val).symm.trans (by rw [h, map_one])
  have ht : GeneralLinear.determinant (glTwist σ n hσ x) =
      (GeneralLinear.determinant (entrywiseAut σ n x))⁻¹ := det_twist n E _
  rw [map_mul, map_mul, map_inv, ht, he, hx, inv_one, one_mul, mul_one]

/-- Even on the split one-dimensional torus the quotient can change. -/
theorem det_twisted_ne_of_sq_ne (δ x : GeneralLinear 1 E) (hx : (x 0 0)^2 ≠ 1) :
    GeneralLinear.determinant (x⁻¹ * δ * glTwist (1 : E ≃ₐ[F] E) 1 (one_mul _) x) ≠
      GeneralLinear.determinant δ := by
  have h := det_twistedConj_one (1 : E ≃ₐ[F] E) (one_mul _) x δ
  rw [TraceFormula.twistedConj_apply] at h
  rw [h, Ne, mul_eq_left, inv_eq_one, Units.ext_iff, rankOneNorm_val]
  rw [pow_two] at hx
  exact hx

end Langlands.Endoscopy.Principal
