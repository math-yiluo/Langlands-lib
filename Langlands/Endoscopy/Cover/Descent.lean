import Langlands.GroupTheory.ExtensionPullback
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Equiv.Basic

/-! # Descent along a cover and an auxiliary extension

The algebraic change of functions and characters in Kaletha, *Covers of reductive
groups and functoriality*, Remark 4.5.2 and §4.7.
-/

noncomputable section

namespace Langlands.Endoscopy.Cover

open Langlands.GroupTheory

universe u v w t r

section

variable {B : Type u} {A : Type v} {E : Type w} {Z : Type t} {D : Type r}
  [Group B] [Group A] [Group E] [Group Z] [Group D]
  (C : GroupExtension A E B) (P : GroupExtension Z D B)

/-- Functions transforming by `χ` on the kernel of `C`. -/
def genuineSpace (χ : A →* ℂˣ) : Submodule ℂ (E → ℂ) where
  carrier := {f | ∀ a e, f (C.inl a * e) = (χ a : ℂ) * f e}
  zero_mem' := by intro a e; simp
  add_mem' := by
    intro f g hf hg a e
    simp only [Pi.add_apply, hf a e, hg a e, mul_add]
  smul_mem' := by
    intro c f hf a e
    simp only [Pi.smul_apply, hf a e, smul_eq_mul, mul_left_comm]

/-- Functions transforming by the inverse character of the kernel. -/
abbrev antiGenuineSpace (χ : A →* ℂˣ) := genuineSpace C χ⁻¹

/-- Characters of the extension with prescribed restriction to its kernel. -/
abbrev ExtensionCharacter (χ : A →* ℂˣ) := {ξ : E →* ℂˣ // ∀ a, ξ (C.inl a) = χ a}

/-- The two restrictions of `μ` on the fibre product, in the order
`(cover element, auxiliary lift)`. The auxiliary character uses the KS sign. -/
structure IsComparingCharacter (χ : A →* ℂˣ) (lam : Z →* ℂˣ)
    (μ : Pullback C.rightHom P.rightHom →* ℂˣ) : Prop where
  genuine : ∀ a, μ ⟨(C.inl a, 1), by change C.rightHom (C.inl a) = P.rightHom 1; simp⟩ = χ a
  auxiliary : ∀ z, μ ⟨(1, P.inl z), by change C.rightHom 1 = P.rightHom (P.inl z); simp⟩ =
    (lam z)⁻¹

end

/-- The algebraic descent of anti-genuine functions and of genuine characters.
The two identities hold on every compatible pair of lifts. The zero-set clause
allows restriction to the preimage of any locus in `B`. -/
def DescentStatement : Prop :=
  ∀ (B : Type u) (A : Type v) (E : Type w) (Z : Type t) (D : Type r)
    [Group B] [Group A] [Group E] [Group Z] [Group D]
    (C : GroupExtension A E B) (P : GroupExtension Z D B)
    (χ : A →* ℂˣ) (lam : Z →* ℂˣ) (μ : Pullback C.rightHom P.rightHom →* ℂˣ),
    IsComparingCharacter C P χ lam μ →
    (∃ L : antiGenuineSpace C χ ≃ₗ[ℂ] antiGenuineSpace P lam,
      (∀ f (p : Pullback C.rightHom P.rightHom),
        (L f).val p.val.2 = f.val p.val.1 * (μ p : ℂ)) ∧
      (∀ f (s : Set B), (∀ d, P.rightHom d ∉ s → (L f).val d = 0) ↔
        (∀ e, C.rightHom e ∉ s → f.val e = 0))) ∧
    ∃ T : ExtensionCharacter C χ ≃ ExtensionCharacter P lam,
      ∀ ξ (p : Pullback C.rightHom P.rightHom),
        (T ξ).val p.val.2 = ξ.val p.val.1 * (μ p)⁻¹

end Langlands.Endoscopy.Cover
