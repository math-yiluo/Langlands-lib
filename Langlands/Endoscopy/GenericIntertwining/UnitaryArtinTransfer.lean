import Langlands.Endoscopy.GenericIntertwining.UnitaryLeviParameter
import Langlands.Endoscopy.GenericIntertwining.ClassicalBlockPairs

/-! # Transfer at minus one for a unitary Levi -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalReflection.Tower QuasiSplitUnitary Correspondence
open _root_.Langlands.LocalFactor.CommonClosure
open scoped Langlands.PadicField.CanonicalLocalField

universe u v

/-- Inclusion in the smaller Weil group, followed by removal of the
extra subgroup membership proof. -/
abbrev UnitaryBlocks.inside {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (D : Extension F)
    (x : base F) (hx : x ∈ sub F D) : weilSubgroup F D :=
  nestedWeilEquiv F (baseExtension F) D bot_le ⟨x,hx⟩

open UnitaryBlocks
attribute [local instance] QuasiSplitUnitary.intermediateAlgebra

/-- The two coset formulas for transfer, together with the identification
of the value minus one in the standalone general linear correspondence. -/
def UnitaryArtinTransferStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (D : Extension F),
    Module.finrank F.Carrier D.field = 2 →
  ∀ (e : ReciprocityFamily F), NormalizedReciprocity F e →
  ∀ (x : base F), reciprocityUnits F e (baseExtension F) x = -1 →
  ∀ (s : base F), s ∉ sub F D →
    (∀ (hx : x ∈ sub F D) (hc : s * x * s⁻¹ ∈ sub F D),
      reciprocityUnits F e D (inside F D x hx * inside F D (s * x * s⁻¹) hc) = -1) ∧
    (x ∉ sub F D → ∀ h₂ : x ^ 2 ∈ sub F D,
      reciprocityUnits F e D (inside F D (x ^ 2) h₂) = -1) ∧
    ∀ (E : PadicField.{v} p) (κ : D.field ≃ₐ[Padic p] E.Carrier),
      ∃ r : ReciprocityCandidate E, ∀ z : weilSubgroup F D, reciprocityUnits F e D z = -1 →
        reciprocityHom E r ((intermediateWeilOf F E D κ).symm z) = -1

end Langlands.Endoscopy.GenericIntertwining
