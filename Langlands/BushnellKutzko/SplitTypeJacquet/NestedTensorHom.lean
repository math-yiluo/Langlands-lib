import Langlands.BushnellKutzko.RepresentationIntertwining
import Langlands.BushnellKutzko.SplitTypeJacquet.CoinductionTransfer
import Langlands.Representation.Twist.PullbackProof

/-! # Tensor intertwiners for subgroups of a common overgroup -/

noncomputable section

open Representation

namespace Langlands.BushnellKutzko.SplitTypeJacquet

section Coinduction

variable {G H H' : Type*} [Group G] [Group H] [Group H']
  {W X A V : Type*} [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup V] [Module ℂ V]

private def intertwiningMapPullback (f : H' ≃* H)
    (ρ : Representation ℂ H W) (π : Representation ℂ H V) :
    ρ.IntertwiningMap π ≃ₗ[ℂ]
      IntertwiningMap (ρ.comp f.toMonoidHom) (π.comp f.toMonoidHom) where
  toFun T := ⟨T.toLinearMap, fun h => T.isIntertwining' (f h)⟩
  invFun T := ⟨T.toLinearMap, fun h => by
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
      using T.isIntertwining' (f.symm h)⟩
  left_inv T := IntertwiningMap.ext rfl
  right_inv T := IntertwiningMap.ext rfl
  map_add' T S := IntertwiningMap.ext rfl
  map_smul' c T := IntertwiningMap.ext rfl

/-- Coinduction compares the Hom spaces on two subgroups of a common overgroup. Both spaces
use the ambient subgroups as their domains and restrict the same tensor factor and target. -/
def nestedTensorHomEquiv {P J Γ : Subgroup G} (hPΓ : P ≤ Γ) (hJΓ : J ≤ Γ)
    [(P.subgroupOf Γ).FiniteIndex] [(J.subgroupOf Γ).FiniteIndex]
    (κ : Representation ℂ P W) (σ : Representation ℂ J X)
    (e : (coind (P.subgroupOf Γ).subtype (κ.comp
        (Subgroup.subgroupOfEquivOfLe hPΓ).toMonoidHom)).Equiv
      (coind (J.subgroupOf Γ).subtype (σ.comp
        (Subgroup.subgroupOfEquivOfLe hJΓ).toMonoidHom)))
    (ξ : Representation ℂ Γ A) (π : Representation ℂ G V) :
    (κ.tprod (ξ.comp (Subgroup.inclusion hPΓ))).IntertwiningMap (π.comp P.subtype) ≃ₗ[ℂ]
      (σ.tprod (ξ.comp (Subgroup.inclusion hJΓ))).IntertwiningMap (π.comp J.subtype) := by
  let eP := intertwiningMapPullback (Subgroup.subgroupOfEquivOfLe hPΓ)
    (κ.tprod (ξ.comp (Subgroup.inclusion hPΓ))) (π.comp P.subtype)
  let eJ := intertwiningMapPullback (Subgroup.subgroupOfEquivOfLe hJΓ)
    (σ.tprod (ξ.comp (Subgroup.inclusion hJΓ))) (π.comp J.subtype)
  let eΓ := coinducedTensorHomEquiv (P.subgroupOf Γ) (J.subgroupOf Γ)
    (κ.comp (Subgroup.subgroupOfEquivOfLe hPΓ).toMonoidHom)
    (σ.comp (Subgroup.subgroupOfEquivOfLe hJΓ).toMonoidHom) e ξ (π.comp Γ.subtype)
  exact eP.trans (eΓ.trans eJ.symm)

end Coinduction

section Twist

variable {G : Type*} [Group G]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- In a tensor type, a scalar twist can be moved from the second factor to the first. -/
theorem tprod_twist_right_eq (χ : G →* ℂˣ) (κ : Representation ℂ G W)
    (ξ : Representation ℂ G V) :
    κ.tprod (Langlands.twist χ ξ) = (Langlands.twist χ κ).tprod ξ := by
  ext g : 1
  apply TensorProduct.ext'
  intro w v
  simp only [Representation.tprod_apply, TensorProduct.map_tmul, Langlands.twist,
    MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul']

end Twist

section CoinductionTwist

variable {G : Type*} [Group G] {P J Γ : Subgroup G}
  {W X A V : Type*} [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup V] [Module ℂ V] {D : Type*} [Group D]

/-- Transfer of tensor intertwiners after twisting the two first factors by the
restrictions of a single character of the common overgroup. -/
def nestedTwistedTensorHomEquiv (hPΓ : P ≤ Γ) (hJΓ : J ≤ Γ)
    [(P.subgroupOf Γ).FiniteIndex] [(J.subgroupOf Γ).FiniteIndex]
    (κ : Representation ℂ P W) (σ : Representation ℂ J X)
    (e : (coind (P.subgroupOf Γ).subtype (κ.comp
        (Subgroup.subgroupOfEquivOfLe hPΓ).toMonoidHom)).Equiv
      (coind (J.subgroupOf Γ).subtype (σ.comp
        (Subgroup.subgroupOfEquivOfLe hJΓ).toMonoidHom)))
    (ξ : Representation ℂ Γ A) (π : Representation ℂ G V)
    (χ : D →* ℂˣ) (δΓ : Γ →* D) (δP : P →* D)
    (hδ : δΓ.comp (Subgroup.inclusion hPΓ) = δP) :
    ((Langlands.twist (χ.comp δP) κ).tprod (ξ.comp (Subgroup.inclusion hPΓ))).IntertwiningMap
        (π.comp P.subtype) ≃ₗ[ℂ]
      ((Langlands.twist (χ.comp (δΓ.comp (Subgroup.inclusion hJΓ))) σ).tprod
        (ξ.comp (Subgroup.inclusion hJΓ))).IntertwiningMap (π.comp J.subtype) := by
  have hpullP : (Langlands.twist (χ.comp δΓ) ξ).comp (Subgroup.inclusion hPΓ) =
      Langlands.twist (χ.comp δP) (ξ.comp (Subgroup.inclusion hPΓ)) := by
    rw [← hδ]
    rfl
  have hP := (congrArg κ.tprod hpullP).trans
    (tprod_twist_right_eq (χ.comp δP) κ (ξ.comp (Subgroup.inclusion hPΓ)))
  have hpullJ : (Langlands.twist (χ.comp δΓ) ξ).comp (Subgroup.inclusion hJΓ) =
      Langlands.twist (χ.comp (δΓ.comp (Subgroup.inclusion hJΓ)))
        (ξ.comp (Subgroup.inclusion hJΓ)) := rfl
  have hJ := (congrArg σ.tprod hpullJ).trans
    (tprod_twist_right_eq (χ.comp (δΓ.comp (Subgroup.inclusion hJΓ))) σ
      (ξ.comp (Subgroup.inclusion hJΓ)))
  rw [← hP, ← hJ]
  exact nestedTensorHomEquiv hPΓ hJΓ κ σ e (Langlands.twist (χ.comp δΓ) ξ) π

end CoinductionTwist

end Langlands.BushnellKutzko.SplitTypeJacquet
