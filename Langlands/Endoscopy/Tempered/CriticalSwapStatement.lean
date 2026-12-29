import Langlands.Endoscopy.Data.Out
import Langlands.Stabilization.Coefficient.Geometry

/-! # The outer group at a simple unitary site -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Tempered
open Data Parameter Langlands.Stabilization.Coefficient

universe u

/-- In product coordinates on the ambient dual, conjugation by the datum
element exchanges the two factors through mutually inverse maps. -/
def CriticalTrace.Swaps {W : Type u} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} (D : EndoscopicDatum L a) : Prop :=
  ∃ (n : ℕ) (e : (ComplexGL n × ComplexGL n) ≃* L.dual) (θ : MulAut (ComplexGL n)),
    Continuous e ∧ ∀ x, D.s * (e x).val * D.s⁻¹ = (e (θ.symm x.2, θ x.1)).val

/-- The dual centre lies in the ambient dual centre, and every datum
automorphism acts by an inner automorphism on the endoscopic dual. -/
def CriticalSwapStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} (D : EndoscopicDatum L a),
    CriticalTrace.Swaps D → centreH D ≤ center L.toMatrixLGroup ∧ Subsingleton D.Out

end Langlands.Endoscopy.Tempered
