import Langlands.Endoscopy.Packet.Pairing
import Langlands.Endoscopy.Real.OuterCoset
import Mathlib.Algebra.Group.TypeTags.Hom

/-! # Even orthogonal packet labels and the component-character fibre -/

noncomputable section

namespace Langlands.Endoscopy.Real

open Packet Multiplicative

universe u

variable {ι : Type u} [Fintype ι] (F : GoodFamily ι) (hz : F.det (z ι) = 0)

/-- The determinant on the full component group, in multiplicative notation. -/
abbrev evenProjection : Multiplicative (F.OEven hz) →* Multiplicative (ZMod 2) :=
  (F.evenDet hz).toAddMonoidHom.toMultiplicative

/-- The fibre of the restriction of pairings used in `GoodFamily.onSOEven`. -/
def EvenLabel (ξ : AddChar (F.SOEven hz) ℂ) :=
  {τ : AddChar (F.OEven hz) ℂ // τ.compAddMonoidHom (F.evenMap hz).toAddMonoidHom = ξ}

/-- A single identification of the determinant kernel works for all connected labels.
The fibre equivalences preserve values and identify the two twist relations. -/
def EvenLabelsStatement : Prop :=
  ∀ {ι : Type u} [Fintype ι] (F : GoodFamily ι) (hz : F.det (z ι) = 0),
    (Function.Surjective (evenProjection F hz) ↔ ∃ i, Odd (F.dim i)) ∧
    ∃ k : Multiplicative (F.SOEven hz) ≃* (evenProjection F hz).ker,
      (∀ x, (k (ofAdd x)).val = ofAdd (F.evenMap hz x)) ∧
      ∀ ξ : AddChar (F.SOEven hz) ℂ,
        ∃ E : EvenLabel F hz ξ ≃ ComponentExtension (evenProjection F hz)
            (ξ.toMonoidHom.toHomUnits.comp k.symm.toMonoidHom),
          (∀ τ x, ((E τ).val (ofAdd x) : ℂ) = τ.val x) ∧
          ∀ τ σ (χ : Multiplicative (ZMod 2) →* ℂˣ),
            (E τ).twist χ = E σ ↔
              ∀ x, σ.val x = (χ (ofAdd (F.evenDet hz x)) : ℂ) * τ.val x

end Langlands.Endoscopy.Real
