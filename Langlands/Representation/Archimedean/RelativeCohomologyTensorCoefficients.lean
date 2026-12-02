import Langlands.Representation.Archimedean.RelativeCohomologyMaps

/-! # Tensoring coefficient maps for relative cohomology -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V W E : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup E] [Module ℂ E]
  {ρV : Representation ℂ K V} {πV : L →ₗ⁅ℂ⁆ Module.End ℂ V}
  {ρW : Representation ℂ K W} {πW : L →ₗ⁅ℂ⁆ Module.End ℂ W}
  (σ : Representation ℂ K E) (τ : L →ₗ⁅ℂ⁆ Module.End ℂ E)

/-- Tensoring with the identity of the coefficient factor preserves intertwining. -/
def tensorRightCoefficientIntertwiners : coefficientIntertwiners ρV πV ρW πW →ₗ[ℂ]
    coefficientIntertwiners (ρV.tprod σ) (lieTensorRepresentation πV τ)
      (ρW.tprod σ) (lieTensorRepresentation πW τ) :=
  ((LinearMap.rTensorHom E).comp (coefficientIntertwiners ρV πV ρW πW).subtype).codRestrict _ (by
    intro f
    obtain ⟨hK, hL⟩ := mem_coefficientIntertwiners.mp f.2
    apply mem_coefficientIntertwiners.mpr
    constructor
    · intro k
      change ∀ v, ((f.1.rTensor E).comp ((ρV.tprod σ) k)) v =
        (((ρW.tprod σ) k).comp (f.1.rTensor E)) v
      apply LinearMap.congr_fun
      apply TensorProduct.ext'
      intro v e
      simp only [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul,
        LinearMap.rTensor_tmul, hK]
    · intro x
      change ∀ v, ((f.1.rTensor E).comp (lieTensorRepresentation πV τ x)) v =
        ((lieTensorRepresentation πW τ x).comp (f.1.rTensor E)) v
      apply LinearMap.congr_fun
      apply TensorProduct.ext'
      intro v e
      simp only [LinearMap.comp_apply, lieTensorRepresentation_tmul,
        map_add, LinearMap.rTensor_tmul, hL])

@[simp] theorem tensorRightCoefficientIntertwiners_apply_tmul
    (f : coefficientIntertwiners ρV πV ρW πW) (v : V) (e : E) :
    (tensorRightCoefficientIntertwiners σ τ f).1 (v ⊗ₜ e) = f.1 v ⊗ₜ e :=
  rfl

/-- A retraction of coefficient maps is still a retraction after tensoring. -/
theorem tensorRightCoefficientIntertwiners_retraction
    (f : coefficientIntertwiners ρV πV ρW πW) (g : coefficientIntertwiners ρW πW ρV πV)
    (h : g.1.comp f.1 = LinearMap.id) :
    (tensorRightCoefficientIntertwiners σ τ g).1.comp
      (tensorRightCoefficientIntertwiners σ τ f).1 = LinearMap.id := by
  apply TensorProduct.ext'
  intro v e
  simp only [LinearMap.comp_apply, tensorRightCoefficientIntertwiners_apply_tmul,
    ← LinearMap.comp_apply g.1 f.1, h, LinearMap.id_apply]

variable {T : Type*} [Ring T] [Algebra ℂ T] [Module T W] [IsScalarTower ℂ T W]
variable (hT : ∀ t : T, Algebra.lsmul ℂ ℂ W t ∈ coefficientIntertwiners ρW πW ρW πW)

include hT in
/-- The algebra on the left tensor factor commutes with the tensor product coefficient actions. -/
theorem tensorRight_lsmul_mem_coefficientIntertwiners (t : T) :
    Algebra.lsmul ℂ ℂ (W ⊗[ℂ] E) t ∈
      coefficientIntertwiners (ρW.tprod σ) (lieTensorRepresentation πW τ)
        (ρW.tprod σ) (lieTensorRepresentation πW τ) := by
  let f : coefficientIntertwiners ρW πW ρW πW := ⟨Algebra.lsmul ℂ ℂ W t, hT t⟩
  have h : Algebra.lsmul ℂ ℂ (W ⊗[ℂ] E) t =
      (tensorRightCoefficientIntertwiners σ τ f).1 := by
    apply TensorProduct.ext'
    intro w e
    simp only [Algebra.lsmul_apply, TensorProduct.smul_tmul',
      tensorRightCoefficientIntertwiners_apply_tmul]
    rfl
  rw [h]
  exact (tensorRightCoefficientIntertwiners σ τ f).2

end Langlands.Archimedean.HarishChandraPair
