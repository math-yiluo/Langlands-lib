import Langlands.Endoscopy.ECR.SelectionTransport
import Langlands.Endoscopy.GLTwist
import Langlands.Representation.Smooth.Contragredient.LocalFieldGelfandKazhdan
import Langlands.Representation.Induction.InnerLeviTransport
import Langlands.Representation.CompactCoefficient.GroupTransport

/-! # The outer tensor in the conjugate contragredient model -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open GeneralLinear BaseChange Shimura.KottwitzDual TwistedExtension MixedProductTensor
open scoped TensorProduct
universe u v r
variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) {d : ℕ}
    {R : Type r} [AddCommGroup R] [Module ℂ R] (τ : Representation ℂ (GeneralLinear d E) R)

/-- The right outer action in the conjugate contragredient model. -/
abbrev conjugateDual := (smoothContragredient τ).comp (entrywiseAut σ d).toMonoidHom

/-- Remove inner conjugation by the signed antidiagonal and use Gelfand–Kazhdan. -/
def pinnedDualEquiv (hd : 0 < d) (ha : IsAdmissible τ) (hi : τ.IsIrreducible) :
    Representation.Equiv (τ.comp (glTwist σ d hσ).toMonoidHom) (conjugateDual σ τ) := by
  cases d with
  | zero => exact False.elim (Nat.lt_irrefl _ hd)
  | succ n =>
    let J := signedAntidiagonalUnit (n+1) E
    let e := innerPullbackEquiv τ J⁻¹
    have k := LocalField.gelfandKazhdanContragredient E n R τ ha hi
    refine Representation.Equiv.mk (e.toLinearEquiv.trans k.choose) (fun g => LinearMap.ext fun x => ?_)
    change k.choose (τ J⁻¹ (τ (glTwist σ (n+1) hσ g) x)) =
      smoothContragredient τ (entrywiseAut σ (n+1) g) (k.choose (τ J⁻¹ x))
    rw [← k.choose_spec, glTwist_apply]
    congr 1
    change (τ J⁻¹ * τ (J * _ * J⁻¹)) x = (τ _ * τ J⁻¹) x
    rw [← map_mul, ← map_mul, ← mul_assoc, inv_mul_cancel_left]

variable {τ} (e : Representation.Equiv (τ.comp (glTwist σ d hσ).toMonoidHom) (conjugateDual σ τ))

/-- Change only the last block of the outer pair. -/
def outerEquiv : (outer (glTwist σ d hσ) τ).Equiv (external τ (conjugateDual σ τ)) :=
  Representation.Equiv.mk (TensorProduct.congr (LinearEquiv.refl ℂ R) e.toLinearEquiv) fun g => by
    apply TensorProduct.ext'
    intro v w
    change τ g.1 v ⊗ₜ[ℂ] e (τ (glTwist σ d hσ g.2) w) =
      τ g.1 v ⊗ₜ[ℂ] conjugateDual σ τ g.2 (e w)
    exact congrArg (fun y => τ g.1 v ⊗ₜ[ℂ] y) (e.toIntertwiningMap.isIntertwining _ _ g.2 w)

/-- The tensor flip transported to the outer tensor with the literal conjugate dual. -/
def dualFlip : TwistedExtension (exchange (glTwist σ d hσ)) (external τ (conjugateDual σ τ)) :=
  (flip (glTwist σ d hσ) τ).transport (outerEquiv σ hσ e)

@[simp] theorem dualFlip_tmul (v : R) (w : SmoothDual τ) :
    (dualFlip σ hσ e).op (v ⊗ₜ[ℂ] w) = e.symm w ⊗ₜ[ℂ] e v := rfl

/-- The scalar ambiguity in Gelfand–Kazhdan cancels in the tensor operator. -/
theorem dualFlip_independent (hc : Continuous σ) (ha : IsAdmissible τ) (hi : τ.IsIrreducible)
    (f : Representation.Equiv (τ.comp (glTwist σ d hσ).toMonoidHom) (conjugateDual σ τ)) :
    (dualFlip σ hσ e).op = (dualFlip σ hσ f).op := by
  let a := glTwistContinuous σ d hσ hc
  let ρ : Representation ℂ (GeneralLinear d E) R := τ.comp a.toMonoidHom
  obtain ⟨c,hc',_⟩ := admissibleSchur_scalarEndomorphism ρ
    (isAdmissible_comp_continuousMulEquiv τ a ha)
    ((isIrreducible_comp_continuousMulEquiv_iff τ a).mpr hi) (f.trans e.symm).toIntertwiningMap
  have he (v : R) : e.symm (f v) = c • v := congrArg (fun l : ρ.IntertwiningMap ρ => l v) hc'
  have hf (v : R) : f v = c • e v := by
    rw [← map_smul, ← he, e.apply_symm_apply]
  ext x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul v w =>
    have hw : e.symm w = c • f.symm w := by
      simpa only [f.apply_symm_apply] using he (f.symm w)
    rw [dualFlip_tmul, dualFlip_tmul, hw, hf v, TensorProduct.smul_tmul]

end Langlands.Endoscopy.ECR.SymmetricBlocks
