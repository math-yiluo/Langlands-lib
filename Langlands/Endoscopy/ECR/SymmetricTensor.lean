import Langlands.Endoscopy.ECR.SymmetricBlocks
import Langlands.Representation.Derivative.MirabolicProductRestrictionFactors
import Langlands.Representation.Induction.BinaryProduct

/-! # Regrouping an ordered Levi tensor in symmetric coordinates -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open GeneralLinear MixedProductTensor
open scoped TensorProduct
universe v w

section Triple
variable (V : Fin 3 → Type w) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- Group the two end factors before the middle one. -/
def tripleLinear : PiTensorProduct ℂ V ≃ₗ[ℂ] (V 0 ⊗[ℂ] V 2) ⊗[ℂ] V 1 :=
  (FiniteTensor.headTailLinearEquiv ℂ V).trans
    ((TensorProduct.congr (LinearEquiv.refl ℂ (V 0))
      ((FiniteTensor.binaryLinearEquiv ℂ (fun i : Fin 2 => V i.succ)).trans
        (TensorProduct.comm ℂ (V 1) (V 2)))).trans (TensorProduct.assoc ℂ _ _ _).symm)

@[simp] theorem tripleLinear_tprod (v : ∀ i, V i) :
    tripleLinear V (PiTensorProduct.tprod ℂ v) = (v 0 ⊗ₜ[ℂ] v 2) ⊗ₜ[ℂ] v 1 := by
  simp only [tripleLinear, LinearEquiv.trans_apply, FiniteTensor.headTailLinearEquiv_tprod,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, FiniteTensor.binaryLinearEquiv_tprod,
    TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul]
  rfl
end Triple

variable {d : ℕ} (hd : 0 < d) {R : Type v} [CommRing R]

/-- Levi-equivariant form of the three-factor regrouping. -/
def tripleEquiv (m : ℕ) {V : Fin 3 → Type w} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i : Fin 3, Representation ℂ (GeneralLinear ((blocks hd (m+1)).size i) R) (V i)) :
    Representation.Equiv ((FiniteTensor.external ρ).comp (coordinates hd R (m+1)).symm.toMonoidHom)
      (external (external (ρ 0) (ρ 2)) (ρ 1)) :=
  Representation.Equiv.mk (tripleLinear V) (fun g => by
    ext v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      MonoidHom.comp_apply, FiniteTensor.external_tprod, tripleLinear_tprod]
    rfl)

/-- With only two positive blocks the missing middle is a trivial line. -/
def doubleEquiv {V : Fin 2 → Type w} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i : Fin 2, Representation ℂ (GeneralLinear ((blocks hd 0).size i) R) (V i)) :
    Representation.Equiv ((FiniteTensor.external ρ).comp (coordinates hd R 0).symm.toMonoidHom)
      (external (external (ρ 0) (ρ 1)) (Representation.trivial ℂ (GeneralLinear 0 R)
        (ULift.{w} ℂ))) := by
  let τ := (external (ρ 0) (ρ 1)).comp (MonoidHom.fst _ (GeneralLinear 0 R))
  refine Representation.Equiv.trans (σ := τ) ?_ (BinaryTensor.firstFactorUnitEquiv τ).symm
  refine Representation.Equiv.mk (FiniteTensor.binaryLinearEquiv ℂ V) ?_
  intro g
  exact LinearMap.ext (fun x => FiniteTensor.binaryLinearEquiv_external ρ
    ((coordinates hd R 0).symm g) x)

end Langlands.Endoscopy.ECR.SymmetricBlocks
