import Langlands.Endoscopy.Cover.RefinedCorrespondence

/-! # Ordinary and genuine representation classes under a character twist -/

namespace Langlands.Endoscopy.Cover

open Refined

universe u v p

section
variable {M : Type u} {X : Type v} [Group M] [Group X]
  (P : Spectrum.{p} M) (Q : Spectrum.{p} X) (π : X →* M) (χ : X →* ℂˣ)

/-- The class `b` is obtained from `a` by pullback and tensoring with `χ`. -/
def IsClassTwist (a : P.Class) (b : Q.Class) : Prop :=
  ∃ f : P.space a ≃ₗ[ℂ] Q.space b, ∀ x v,
    Q.action b x (f v) = (χ x : ℂ) • f (P.action a (π x) v)

/-- Compatibility of the two chosen local admissibility tests with scalar twists
on the same space. -/
def TwistAdmissible : Prop :=
  ∀ (V : ModuleCat.{p} ℂ) (a : Representation ℂ M V) (b : Representation ℂ X V),
    (∀ x v, b x v = (χ x : ℂ) • a (π x) v) →
    (P.irreducibleAdmissible V a ↔ Q.irreducibleAdmissible V b)

end

/-- Descent, twisting and the ambiguity of the pair in Kaletha, Remarks 6.4.5–6. -/
def LeviRepTwistStatement : Prop :=
  ∀ {M : Type u} {X : Type v} [Group M] [Group X] [TopologicalSpace M] [TopologicalSpace X]
    [IsTopologicalGroup M] [IsTopologicalGroup X]
    (i : rootsOfUnity 2 ℂ →* X) (π : X →* M), TopologicalGroup.IsSES i π →
    ∀ (χ : GenuineCharacter i),
    (∀ (V : ModuleCat.{p} ℂ) (b : Representation ℂ X V),
      (∀ z v, b (i z) v = ((z : ℂˣ) : ℂ) • v) ↔
        ∃! a : Representation ℂ M V, ∀ x v, b x v = (χ.val x : ℂ) • a (π x) v) ∧
    (∀ (V : ModuleCat.{p} ℂ) (a : Representation ℂ M V),
      ∃! b : Representation ℂ X V, ∀ x v, b x v = (χ.val x : ℂ) • a (π x) v) ∧
    (∀ ψ : GenuineCharacter i, ∃! δ : M →ₜ* ℂˣ, ∀ x, χ.val x = ψ.val x * δ (π x)) ∧
    ∀ (P : Spectrum.{p} M) (Q : Spectrum.{p} X),
      TwistAdmissible P Q π χ.val.toMonoidHom →
      (∃! e : P.Class ≃ {b : Q.Class // Genuine i Q b},
        ∀ a, IsClassTwist P Q π χ.val.toMonoidHom a (e a).val) ∧
      ∀ (ψ : GenuineCharacter i) (δ : M →ₜ* ℂˣ), (∀ x, χ.val x = ψ.val x * δ (π x)) →
        ∀ (a a' : P.Class) (b b' : Q.Class),
          IsClassTwist P Q π χ.val.toMonoidHom a b →
          IsClassTwist P Q π ψ.val.toMonoidHom a' b' →
          (b = b' ↔ IsClassTwist P P (MonoidHom.id M) δ.toMonoidHom a a')

end Langlands.Endoscopy.Cover
