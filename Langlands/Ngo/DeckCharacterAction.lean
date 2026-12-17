import Langlands.Ngo.WeylAction
import Langlands.Ngo.Local.CameralArc

/-! # Action of the cameral deck group on the character lattice -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Ngo

variable {ι M M' Θ : Type*} [Group Θ] [AddCommGroup M] [AddCommGroup M']
  {P : RootDatum ι M M'} (act : Θ →* P.Aut)

/-- The action on characters of the semidirect product of the Weyl group
and a group of automorphisms of the root datum. -/
def deckCharacterAction :
    SemidirectProduct P.weylGroup Θ (weylAction act) →* (M ≃ₗ[ℤ] M) :=
  MonoidHom.mk' (fun g => (weylLift act g).weightEquiv) (by
    intro g h
    rw [map_mul]
    ext
    rfl)

theorem deckCharacterAction_apply (g : SemidirectProduct P.weylGroup Θ (weylAction act))
    (χ : M) :
    deckCharacterAction act g χ =
      Local.characterAction P g.left ((act g.right).weightEquiv χ) := rfl

theorem deckCharacterAction_inl (w : P.weylGroup) :
    deckCharacterAction act (SemidirectProduct.inl w) = Local.characterAction P w := by
  change (w.val * act 1).weightEquiv = w.val.weightEquiv
  rw [map_one, mul_one]

theorem deckCharacterAction_inr (θ : Θ) :
    deckCharacterAction act (SemidirectProduct.inr θ) = (act θ).weightEquiv := by
  change ((1 : P.Aut) * act θ).weightEquiv = (act θ).weightEquiv
  rw [one_mul]

theorem deckCharacterAction_comp_inl :
    (deckCharacterAction act).comp SemidirectProduct.inl = Local.characterAction P :=
  MonoidHom.ext (deckCharacterAction_inl act)

end Langlands.Ngo
