import Langlands.Global.AdelicRelativeSpectralEquivariance
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.GLTwoTransfer

/-! # Weyl reflection and exchanged Borel models for the relative transform of GL₂ over ℚ -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme AdelicGroupPoints Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace GLTwoRelative

/-- The Levi isomorphism `c` of the ordinary exchange, read as a self-conjugation of the
diagonal Levi in the sense of `IsWeylConjugation`, `c(m) = w⁻¹ m w`. -/
abbrev reflection (b : GLTwoBorels) : GLTwo.M ⟶ GLTwo.M := b.ordinary.levi.inv

/-- The ordinary exchange presents the nontrivial Weyl element of the upper Borel. The pair
`(w, c)` is a self-conjugation of the upper Borel, the relative parameter space is a line and
the real parameter map of `(w, c)` acts on it by `-1`. -/
def IsReflection (b : GLTwoBorels) : Prop :=
  IsWeylConjugation b.X.p b.X.l b.X.p b.X.l GLTwo.w (reflection b) ∧
    Module.finrank ℝ (relativeParameterSpace (F := ℚ) b.X.p) = 1 ∧
    ∀ ν ∈ relativeParameterSpace (F := ℚ) b.X.p,
      realWeylParameter b.X.l (reflection b) b.X.π ν = -ν

/-- In every relative transform datum for the upper Borel alone, the relative coordinate is
one-dimensional and the Weyl index set has exactly two elements. Their coordinate maps are
`x ↦ x` and `x ↦ -x`. -/
def HasReflectionIndex (b : GLTwoBorels) : Prop :=
  ∀ S : RelativeSpectralData (fun _ : Unit => b.X), S.m () = 1 ∧
    ∃ t₀ t₁ : S.T () (), t₀ ≠ t₁ ∧ (∀ t, t = t₀ ∨ t = t₁) ∧
      (∀ x, S.τ () () t₀ x = x) ∧ ∀ x, S.τ () () t₁ x = -x

/-- Compatibility of the imaginary actions with the exchanged Borel model. A unitary
`L : H_X → H_Y` acts on continuous sections by left translation by the rational exchange
`w⁻¹`. It carries the action at `ν` on the upper Borel to the action at the reflected
parameter on the lower Borel. At the origin every standard operator from the lower to the
upper Borel intertwines the two actions. -/
def IsTransportCompatible (b : GLTwoBorels) : Prop :=
  ∀ (ρX : RealCharacterParameter ℚ b.X.P →
      Representation ℂ (AdelicGroupPoints ℚ GLTwo.G) b.X.Space)
    (ρY : RealCharacterParameter ℚ b.Y.P →
      Representation ℂ (AdelicGroupPoints ℚ GLTwo.G) b.Y.Space),
    IsImaginaryInducedAction b.X ρX → IsImaginaryInducedAction b.Y ρY →
    (∃ L : b.X.Space ≃ₗᵢ[ℂ] b.Y.Space,
      (∀ h v, b.X.IsSection h v →
        b.Y.IsSection (L h) (fun g => v (GLTwoTransfer.exchange⁻¹ * g))) ∧
      ∀ ν y h, L (ρX ν y h) = ρY (realWeylParameter b.X.l (reflection b) b.Y.π ν) y (L h)) ∧
    ∀ I : b.Y.Space →L[ℂ] b.X.Space, b.Y.IsStandardAtZero b.X I →
      ∀ y h, I (ρY 0 y h) = ρX 0 y (I h)

end GLTwoRelative

/-- For the upper and lower Borels of `GL₂` over `ℚ`: the ordinary exchange is the Weyl
reflection on the relative parameter, every relative transform datum for the upper Borel is
indexed by the identity and this reflection, and the imaginary actions are compatible with
the exchanged Borel model after transport. -/
def GLTwoRelativeEquivarianceStatement : Prop :=
  Nonempty GLTwoBorels ∧ ∀ b : GLTwoBorels,
    GLTwoRelative.IsReflection b ∧ GLTwoRelative.HasReflectionIndex b ∧
      GLTwoRelative.IsTransportCompatible b

end Langlands.Global
