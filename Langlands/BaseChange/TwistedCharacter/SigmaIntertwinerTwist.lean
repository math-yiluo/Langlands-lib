import Langlands.BaseChange.TwistedCharacter.TwistRegularity
import Langlands.BaseChange.SigmaLiftTransport

/-!
# σ-intertwiners of character twists

* `SigmaIntertwiner.twist`: if `A : τ ≅ τ^σ` and the character `η` of `GL_n(E)` is
  σ-invariant, the same linear map is an isomorphism `τ ⊗ η ≅ (τ ⊗ η)^σ`.
* `Representation.Equiv.compHom`: an isomorphism of representations of `H` gives one of their
  pullbacks along a group homomorphism `G → H`; `twistCompEquiv` identifies the pullback of a
  twist with the twist of the pullback.
-/

noncomputable section

namespace Langlands.BaseChange

universe uF uE uW uW' uG uH

section Twist

variable {F : Type uF} {E : Type uE} [CommRing F] [CommRing E] [Algebra F E] {n : ℕ}
  {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- A σ-intertwiner of `τ` is also one of `τ ⊗ η` for a σ-invariant character `η`. -/
def SigmaIntertwiner.twist {σ : E ≃ₐ[F] E} {τ : Representation ℂ (GeneralLinear n E) W}
    (A : SigmaIntertwiner σ n τ) (η : GeneralLinear n E →* ℂˣ)
    (hη : ∀ g, η (entrywiseAut σ n g) = η g) :
    SigmaIntertwiner σ n (Langlands.twist η τ) :=
  Representation.Equiv.mk A.toLinearEquiv fun g => by
    change A.toLinearMap ∘ₗ ((η g : ℂ) • τ g) =
      ((η (entrywiseAut σ n g) : ℂ) • τ (entrywiseAut σ n g)) ∘ₗ A.toLinearMap
    rw [LinearMap.comp_smul, A.isIntertwining' g, hη g, LinearMap.smul_comp]
    rfl

@[simp]
theorem SigmaIntertwiner.twist_toLinearMap {σ : E ≃ₐ[F] E}
    {τ : Representation ℂ (GeneralLinear n E) W} (A : SigmaIntertwiner σ n τ)
    (η : GeneralLinear n E →* ℂˣ) (hη : ∀ g, η (entrywiseAut σ n g) = η g) :
    (A.twist η hη).toLinearMap = A.toLinearMap := rfl

end Twist

section Comp

variable {G : Type uG} {H : Type uH} [Group G] [Group H]
  {V : Type uW} [AddCommGroup V] [Module ℂ V] {V' : Type uW'} [AddCommGroup V'] [Module ℂ V']

/-- Pull an isomorphism of representations back along a group homomorphism. -/
def _root_.Representation.Equiv.compHom {ρ : Representation ℂ H V} {ρ' : Representation ℂ H V'}
    (e : ρ.Equiv ρ') (f : G →* H) : Representation.Equiv (ρ.comp f) (ρ'.comp f) :=
  Representation.Equiv.mk e.toLinearEquiv fun g => by
    change e.toLinearEquiv.toLinearMap ∘ₗ ρ (f g) = ρ' (f g) ∘ₗ e.toLinearEquiv.toLinearMap
    exact e.isIntertwining' (f g)

@[simp]
theorem _root_.Representation.Equiv.compHom_toLinearEquiv {ρ : Representation ℂ H V}
    {ρ' : Representation ℂ H V'} (e : ρ.Equiv ρ') (f : G →* H) :
    (e.compHom f).toLinearEquiv = e.toLinearEquiv := rfl

/-- The pullback of a twist is the twist of the pullback by the pulled-back character. -/
def twistCompEquiv (η : H →* ℂˣ) (ρ : Representation ℂ H V) (f : G →* H) :
    Representation.Equiv ((Langlands.twist η ρ).comp f) (Langlands.twist (η.comp f) (ρ.comp f)) :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ V) fun _ => rfl

end Comp

end Langlands.BaseChange
