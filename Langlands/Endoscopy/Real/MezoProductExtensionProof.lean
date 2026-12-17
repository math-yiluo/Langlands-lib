import Langlands.Endoscopy.Real.MezoProductStatement

/-! # The stable product form on the auxiliary test quotient -/

set_option autoImplicit false

namespace Langlands.Endoscopy.Real
open Mezo

universe u v p h s t

/-- The normalized packet integral is the unique continuous extension of the
product of the two stable forms. -/
theorem mezoProductExtension : MezoProductExtensionStatement.{u,v,p,h,s,t} := by
  intro A B d D H J
  let := D.top
  have hcont : Continuous J.product := J.continuous.const_smul (J.scale : ℂ)⁻¹
  have ht : J.product.comp D.includeTensor = d.tensor := by
    apply TensorProduct.ext'
    intro x y
    rw [LinearMap.comp_apply, Auxiliary.PacketComparison.product, LinearMap.smul_apply,
      smul_eq_mul, J.pure, Parameters.tensor_pure, inv_mul_cancel_left₀ J.scale.ne_zero]
  refine ⟨⟨hcont, ht⟩, ?_⟩
  intro S hS
  apply LinearMap.coe_injective
  apply D.dense.equalizer hS.1 hcont
  funext z
  exact DFunLike.congr_fun (hS.2.trans ht.symm) z

end Langlands.Endoscopy.Real
