import Langlands.Endoscopy.Packet.Pairing

/-! # Central quotient in isomorphism-class coordinates for even orthogonal labels -/

namespace Langlands.Endoscopy.Real

open Packet

universe u

/-- Quotienting by the central sign kills the multiplicity parity vector, both in the full group
and in the determinant kernel. A character descends exactly when it kills that vector. -/
def EvenClassQuotientStatement : Prop :=
  ∀ {ι : Type u} [Fintype ι] (F : GoodFamily ι) (hz : F.det (z ι) = 0),
    ∃ (hp : F.classParity ∈ LinearMap.ker F.classDet)
      (P : A F.Class →ₗ[ZMod 2] F.OEven hz)
      (P₀ : LinearMap.ker F.classDet →ₗ[ZMod 2] F.SOEven hz),
      Function.Surjective P ∧ Function.Surjective P₀ ∧
      (∀ x, P (F.collapse x) = F.centralRelations.mkQ x) ∧
      (F.evenDet hz).comp P = F.classDet ∧
      (∀ x, F.evenMap hz (P₀ x) = P x.val) ∧
      (∀ y, P y = 0 ↔ y = 0 ∨ y = F.classParity) ∧
      (∀ y, P₀ y = 0 ↔ y = 0 ∨ y = ⟨F.classParity, hp⟩) ∧
      (∀ χ : AddChar (A F.Class) ℂ,
        CharacterDescends P.toAddMonoidHom χ ↔ χ F.classParity = 1) ∧
      ∀ χ : AddChar (LinearMap.ker F.classDet) ℂ,
        CharacterDescends P₀.toAddMonoidHom χ ↔ χ ⟨F.classParity, hp⟩ = 1

end Langlands.Endoscopy.Real
