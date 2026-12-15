import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

/-! # The local factors in the product comparison of AGIKMS, Appendix E.3 -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real

universe u v i j

/-- The two distributions evaluated on a common space of available tests. -/
structure LocalFormPair where
  Test : Type u
  [add : AddCommGroup Test]
  [module : Module ℂ Test]
  twisted : Test →ₗ[ℂ] ℂ
  stable : Test →ₗ[ℂ] ℂ

attribute [instance] LocalFormPair.add LocalFormPair.module

/-- Pull the stable distribution back along a supplied linear transfer. -/
def LocalFormPair.ofTransfer {X : Type u} {Y : Type v}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (N : X →ₗ[ℂ] ℂ) (G : Y →ₗ[ℂ] ℂ) (T : X →ₗ[ℂ] Y) : LocalFormPair.{u} where
  Test := X
  twisted := N
  stable := G.comp T

/-- A witness for cancellation on the actual test space. -/
def LocalFormPair.HasNonzeroTest (P : LocalFormPair) : Prop :=
  ∃ x : P.Test, P.stable x ≠ 0

/-- One distinguished real place, auxiliary real places `A` and retained finite places `S`. -/
structure LocalFormFamily (A : Type i) (S : Type j) where
  distinguished : LocalFormPair.{u}
  auxiliary : A → LocalFormPair.{u}
  finite : S → LocalFormPair.{v}

namespace LocalFormFamily

/-- Equality of products evaluated independently on every pure tuple of tests. -/
def ProductIdentity {A : Type i} {S : Type j} [Fintype A] [Fintype S]
    (F : LocalFormFamily A S) : Prop :=
  ∀ (x : F.distinguished.Test) (y : ∀ a, (F.auxiliary a).Test) (z : ∀ s, (F.finite s).Test),
    F.distinguished.twisted x * (∏ a, (F.auxiliary a).twisted (y a)) *
      (∏ s, (F.finite s).twisted (z s)) =
    F.distinguished.stable x * (∏ a, (F.auxiliary a).stable (y a)) *
      (∏ s, (F.finite s).stable (z s))

/-- Local comparisons, with witnesses that the stable factors can all be cancelled. -/
structure LocalIdentities {A : Type i} {S : Type j} (F : LocalFormFamily A S) (c b : ℂ) : Prop where
  distinguished : F.distinguished.twisted = c • F.distinguished.stable
  auxiliary : ∀ a, (F.auxiliary a).twisted = b • (F.auxiliary a).stable
  finite : ∀ s, (F.finite s).twisted = (F.finite s).stable
  distinguished_nonzero : F.distinguished.HasNonzeroTest
  auxiliary_nonzero : ∀ a, (F.auxiliary a).HasNonzeroTest
  finite_nonzero : ∀ s, (F.finite s).HasNonzeroTest

/-- Equality of the two forms at every real place on their common tests. -/
def RealFormsAgree {A : Type i} {S : Type j} (F : LocalFormFamily A S) : Prop :=
  F.distinguished.twisted = F.distinguished.stable ∧
    ∀ a, (F.auxiliary a).twisted = (F.auxiliary a).stable

end LocalFormFamily

/-- The scalar relation for one family in the proof of AGIKMS Lemma E.3.1. -/
def LocalFormProductStatement : Prop :=
  ∀ {A : Type i} {S : Type j} [Fintype A] [Fintype S] (F : LocalFormFamily.{u,v} A S)
    (c b : ℂ), F.ProductIdentity → F.LocalIdentities c b → c * b ^ Fintype.card A = 1

universe u' v' i' j'

/-- The same two multipliers occur in both families, as in (♭) of AGIKMS, p. 198. -/
def ConsecutiveLocalFormProductsStatement : Prop :=
  ∀ {A : Type i} {S : Type j} {A' : Type i'} {S' : Type j'}
    [Fintype A] [Fintype S] [Fintype A'] [Fintype S']
    (F : LocalFormFamily.{u,v} A S) (F' : LocalFormFamily.{u',v'} A' S') (c b : ℂ),
    Fintype.card A' = Fintype.card A + 1 →
    F.ProductIdentity → F.LocalIdentities c b →
    F'.ProductIdentity → F'.LocalIdentities c b →
    c = 1 ∧ b = 1 ∧ F.RealFormsAgree ∧ F'.RealFormsAgree

section SmallDegrees

/-- Two real places and one retained finite place. -/
def degreeTwoFamily (d a : LocalFormPair.{u}) (s : LocalFormPair.{v}) :
    LocalFormFamily Unit Unit :=
  ⟨d, fun _ => a, fun _ => s⟩

/-- Three real places and one retained finite place. -/
def degreeThreeFamily (d a₀ a₁ : LocalFormPair.{u}) (s : LocalFormPair.{v}) :
    LocalFormFamily Bool Unit :=
  ⟨d, fun t => if t then a₁ else a₀, fun _ => s⟩

-- Specialize both statements conditionally and read off each real form separately.
example (single : LocalFormProductStatement.{u,v,0,0})
    (both : ConsecutiveLocalFormProductsStatement.{u,v,0,0,u,v,0,0})
    (d a d' a₀ a₁ : LocalFormPair.{u}) (s s' : LocalFormPair.{v}) (c b : ℂ)
    (p : (degreeTwoFamily d a s).ProductIdentity)
    (q : (degreeTwoFamily d a s).LocalIdentities c b)
    (p' : (degreeThreeFamily d' a₀ a₁ s').ProductIdentity)
    (q' : (degreeThreeFamily d' a₀ a₁ s').LocalIdentities c b) :
    c * b = 1 ∧ c * b ^ 2 = 1 ∧ c = 1 ∧ b = 1 ∧
      d.twisted = d.stable ∧ a.twisted = a.stable ∧ d'.twisted = d'.stable ∧
      a₀.twisted = a₀.stable ∧ a₁.twisted = a₁.stable := by
  have h := single (degreeTwoFamily d a s) c b p q
  have h' := single (degreeThreeFamily d' a₀ a₁ s') c b p' q'
  rw [Fintype.card_unit, pow_one] at h
  rw [Fintype.card_bool] at h'
  obtain ⟨hc, hb, ⟨hd, ha⟩, ⟨hd', ha'⟩⟩ :=
    both (degreeTwoFamily d a s) (degreeThreeFamily d' a₀ a₁ s') c b
      (by rw [Fintype.card_bool, Fintype.card_unit]) p q p' q'
  exact ⟨h, h', hc, hb, hd, ha (), hd', ha' false, ha' true⟩

end SmallDegrees

end Langlands.Endoscopy.Real
