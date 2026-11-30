import Langlands.BushnellKutzko.SimpleTypes
import Langlands.Group.GL.BlockDeterminant
import Langlands.Representation.Twist.SubquotientProof

/-! # Tensor powers and determinant twists for simple types -/

noncomputable section

open scoped BigOperators TensorProduct

namespace Langlands.BushnellKutzko

section Tensor

variable {J H H' W W' X X' : Type*} [Group J] [Group H] [Group H']
  [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  [AddCommGroup X] [Module ℂ X] [AddCommGroup X'] [Module ℂ X']

private theorem tensorPower_apply_tprod (ρ : Representation ℂ H W) {m : ℕ}
    (g : Fin m → H) (v : Fin m → W) :
    tensorPowerRepresentation ρ m g (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (fun i => ρ (g i) (v i)) :=
  PiTensorProduct.map_tprod _ _

private theorem twist_apply (ρ : Representation ℂ H W) (χ : H →* ℂˣ) (g : H) (v : W) :
    Langlands.twist χ ρ g v = (χ g : ℂ) • ρ g v := rfl

/-- Intertwining the factors of two inflated homogeneous tensor powers intertwines
the tensor powers, also on different carriers. -/
def tensorPowerEquivOfFactors {m : ℕ} (ρ : Representation ℂ H W)
    (ρ' : Representation ℂ H' W') (red : J →* (Fin m → H)) (red' : J →* (Fin m → H'))
    (e : Fin m → W ≃ₗ[ℂ] W')
    (he : ∀ j i v, e i (ρ (red j i) v) = ρ' (red' j i) (e i v)) :
    Representation.Equiv ((tensorPowerRepresentation ρ m).comp red)
      ((tensorPowerRepresentation ρ' m).comp red') :=
  Representation.Equiv.mk (PiTensorProduct.congr e) fun j => by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      MonoidHom.comp_apply, tensorPower_apply_tprod, PiTensorProduct.congr_tprod]
    exact congrArg (PiTensorProduct.tprod ℂ) (funext fun i => he j i (v i))

/-- Inner conjugation in each factor changes the inflated tensor power by an equivalence. -/
def tensorPowerEquivOfConjugation {m : ℕ} (ρ : Representation ℂ H W)
    (red red' : J →* (Fin m → H)) (c : Fin m → H)
    (hc : ∀ j i, red' j i = c i * red j i * (c i)⁻¹) :
    Representation.Equiv ((tensorPowerRepresentation ρ m).comp red)
      ((tensorPowerRepresentation ρ m).comp red') := by
  refine tensorPowerEquivOfFactors ρ ρ red red'
    (fun i => LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.asGroupHom (c i))) fun j i v => ?_
  change ρ (c i) (ρ (red j i) v) = ρ (red' j i) (ρ (c i) v)
  have h : red' j i * c i = c i * red j i := by rw [hc, inv_mul_cancel_right]
  simpa only [map_mul, Module.End.mul_apply] using
    DFunLike.congr_fun (congrArg ρ h.symm) v

/-- The tensor power of a scalar twist is the twist of the tensor power by the
product of the factor characters. -/
theorem tensorPowerInflation_twist {m : ℕ} (ρ : Representation ℂ H W)
    (red : J →* (Fin m → H)) (χ : H →* ℂˣ) (ξ : J →* ℂˣ)
    (hξ : ∀ j, ξ j = ∏ i, χ (red j i)) :
    (tensorPowerRepresentation (Langlands.twist χ ρ) m).comp red =
      Langlands.twist ξ ((tensorPowerRepresentation ρ m).comp red) := by
  apply MonoidHom.ext
  intro j
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  simp only [LinearMap.compMultilinearMap_apply, MonoidHom.comp_apply,
    tensorPower_apply_tprod, twist_apply]
  rw [(PiTensorProduct.tprod ℂ).map_smul_univ, hξ, Units.coe_prod]

/-- Tensor two equivalences of complex representations of the same group. -/
def tensorRepresentationEquiv {ρ : Representation ℂ J W} {ρ' : Representation ℂ J W'}
    {σ : Representation ℂ J X} {σ' : Representation ℂ J X'}
    (e : ρ.Equiv ρ') (f : σ.Equiv σ') : (ρ.tprod σ).Equiv (ρ'.tprod σ') :=
  Representation.Equiv.mk (TensorProduct.congr e.toLinearEquiv f.toLinearEquiv)
    (fun j => (e.toIntertwiningMap.tensor f.toIntertwiningMap).isIntertwining' j)

/-- A scalar twist of either tensor factor has the same action on the tensor product. -/
theorem tprod_twist_left_eq_right (ρ : Representation ℂ J W) (σ : Representation ℂ J X)
    (ξ : J →* ℂˣ) : (Langlands.twist ξ ρ).tprod σ = ρ.tprod (Langlands.twist ξ σ) := by
  apply MonoidHom.ext
  intro j
  apply TensorProduct.ext'
  intro v w
  simp only [Representation.tprod_apply, TensorProduct.map_tmul, twist_apply,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul]

end Tensor

/-- A determinant twist preserves cuspidality because the unipotent radicals in its
definition have determinant one. -/
theorem isCuspidal_twist_determinant {k W : Type*} [Field k] [AddCommGroup W] [Module ℂ W]
    {f : ℕ} {ρ : Representation ℂ (GeneralLinear f k) W}
    (hρ : FiniteGeneralLinear.IsCuspidal ρ) (χ : kˣ →* ℂˣ) :
    FiniteGeneralLinear.IsCuspidal (Langlands.twist (χ.comp GeneralLinear.determinant) ρ) := by
  intro B hB v hv
  apply hρ B hB v
  intro u hu
  obtain ⟨g, hg, rfl⟩ := hu
  change B.leviProjection k g = 1 at hg
  have hd : GeneralLinear.determinant g.val = 1 := by
    rw [GeneralLinear.determinant_blockParabolic B g, hg]
    simp
  change ρ g.val v = v
  simpa only [twist_apply, MonoidHom.comp_apply, hd, map_one,
    Units.val_one, one_smul] using hv g.val ⟨g, hg, rfl⟩

end Langlands.BushnellKutzko
