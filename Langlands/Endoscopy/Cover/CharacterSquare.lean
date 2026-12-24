import Langlands.Endoscopy.Cover.RelativeCharacter

/-! # Recognizing a double cover by the square of a genuine character -/

namespace Langlands.Endoscopy.Cover
open Langlands.GroupTheory

universe u

/-- An algebraic identification of double covers respecting two genuine characters. -/
def IdentifiesCharacters {S A V : Type u} [Group S] [Group A] [Group V]
    (R : GroupExtension (rootsOfUnity 2 ℂ) A S) (E : GroupExtension (rootsOfUnity 2 ℂ) V S)
    (χ : A →* ℂˣ) (θ : V →* ℂˣ) (e : A ≃* V) : Prop :=
  (∀ z, e (R.inl z) = E.inl z) ∧ (∀ l, E.rightHom (e l) = R.rightHom l) ∧
    χ = θ.comp e.toMonoidHom

/-- The square of the parameter is ordinary. Its ordinary character detects
when another genuine character gives the same extension with character. -/
def CharacterSquareStatement : Prop :=
  RelativeCharacterStatement.{u,u,u} → WeilEvaluationStatement.{u,u,u} →
  ∀ {Γ M W : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [Group W] [TopologicalSpace W]
    (ρ : Representation ℤ Γ M) (q : W →ₜ* Γ) {S : Type u} [CommGroup S] [TopologicalSpace S]
    (L : ordinaryCocycles ρ q →* (S →ₜ* ℂˣ)) (hL : IsOrdinaryTorusLLC ρ q L)
    (hd : BoundedCochainLifting ρ q), TorusCoverAt ρ q L hL hd →
    ∀ (x : PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity 2 ℂ) (t : TwoCocycle ρ),
      Represents ρ x t →
      let U := universalTorusExtension ρ q L hL hd
      let R := torusExtension ρ q L hL hd x
      let i := toFinitePushout U (universalTorusCentral ρ q L hL hd) x
      ∀ (r : ParameterCochain t q),
        (∃! χ, HasFiniteParameter R i r χ) ∧
        ∃ z : ordinaryCocycles ρ q, (∀ w, z.val w = r.val w ^ 2) ∧
          ∀ χ, HasFiniteParameter R i r χ →
          (∀ l, χ.val l ^ 2 = L z (R.rightHom l)) ∧
          ∀ {V : Type u} [Group V] (E : GroupExtension (rootsOfUnity 2 ℂ) V S)
            (θ : V →* ℂˣ), (∀ a, θ (E.inl a) = (a : ℂˣ)) →
            ((∀ v, θ v ^ 2 = L z (E.rightHom v)) ↔
              ∃! e, IdentifiesCharacters R E χ.val.toMonoidHom θ e)

end Langlands.Endoscopy.Cover
