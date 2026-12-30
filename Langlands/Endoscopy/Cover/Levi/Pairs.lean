import Langlands.Endoscopy.Cover.Levi.RepTwist
import Langlands.GroupTheory.ExtensionPullback

/-! # A conditional assignment from torus characters to genuine Levi representations -/

namespace Langlands.Endoscopy.Cover

open Refined GroupTheory

universe u v w r s t l p

/-- Transport a partial correspondence on a fixed torus through the pullback
of Remark 6.4.6, with its compatibility under ordinary twists explicit. -/
def LeviPairsStatement : Prop :=
  ∀ {S : Type u} {M : Type v} {A : Type w} [Group S] [Group M] [CommGroup A]
    [TopologicalSpace M] [TopologicalSpace A] [IsTopologicalGroup A]
    {X : Type r} {Y : Type s} {Z : Type t} {E : Type l}
    [Group X] [Group Y] [Group Z] [Group E]
    [TopologicalSpace X] [TopologicalSpace Y] [IsTopologicalGroup Y] [TopologicalSpace Z]
    (j : S →* M) (q : M →ₜ* A)
    (U : GroupExtension (rootsOfUnity 2 ℂ) X S) (B : GroupExtension (rootsOfUnity 2 ℂ) Y A)
    (V : GroupExtension (rootsOfUnity 2 ℂ) Z S) (L : GroupExtension (rootsOfUnity 2 ℂ) E M),
    TopologicalGroup.IsSES B.inl B.rightHom →
    ∀ (g : E →* Y), (∀ x, B.rightHom (g x) = q (L.rightHom x)) →
    (∀ z, g (L.inl z) = B.inl z) →
    ∀ (m : Pullback ((q.toMonoidHom.comp j).comp U.rightHom) B.rightHom →* Z)
      (d : GenuineCharacter B.inl → (GenuineCharacter V.inl ≃ GenuineCharacter U.inl)),
    (∀ χ θ y, θ.val (m y) = (d χ θ).val y.val.1 * χ.val y.val.2) →
    ∀ (P : Spectrum.{p} M) (Q : Spectrum.{p} E)
      (h : GenuineCharacter B.inl → (P.Class ≃ {b : Q.Class // Genuine L.inl Q b})),
    (∀ χ a, IsClassTwist P Q L.rightHom (χ.val.toMonoidHom.comp g) a (h χ a).val) →
    ∀ (rule : GenuineCharacter U.inl → P.Class → Prop),
    (∀ α a a', rule α a → rule α a' → a = a') →
    (∀ (α α' : GenuineCharacter U.inl) (δ : A →ₜ* ℂˣ),
      (∀ x, α'.val x = α.val x * δ (q (j (U.rightHom x)))) →
      ∀ a, rule α a → ∃ a', rule α' a' ∧
        IsClassTwist P P (MonoidHom.id M) (δ.comp q).toMonoidHom a a') →
    let assigns := fun (χ : GenuineCharacter B.inl) θ b =>
      ∃ a, rule (d χ θ) a ∧ h χ a = b
    (∀ χ ψ : GenuineCharacter B.inl, ∃! δ : A →ₜ* ℂˣ,
      (∀ y, χ.val y = ψ.val y * δ (B.rightHom y)) ∧
      ∀ θ x, (d ψ θ).val x = (d χ θ).val x * δ (q (j (U.rightHom x)))) ∧
    (∀ χ ψ θ b, assigns χ θ b ↔ assigns ψ θ b) ∧
    (∀ χ θ, (∃ a, rule (d χ θ) a) → ∃! b, ∀ ψ, assigns ψ θ b) ∧
    ((∀ α α' a, rule α a → rule α' a → α = α') →
      ∀ χ ψ θ θ' b, assigns χ θ b → assigns ψ θ' b → θ = θ')

end Langlands.Endoscopy.Cover
