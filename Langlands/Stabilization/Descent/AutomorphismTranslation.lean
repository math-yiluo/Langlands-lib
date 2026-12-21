import Langlands.Stabilization.Coefficient.Geometry

/-! # The central translation attached to an endoscopic automorphism -/

namespace Langlands.Stabilization.Descent

open Coefficient Endoscopy.Data Endoscopy.Parameter

/-- MW VI.6.4. An automorphism moves the twisted element by a fixed central
factor on either side. Both factors depend multiplicatively on the automorphism. -/
def AutomorphismTranslationStatement : Prop :=
  ∀ {W : Type*} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} (D : EndoscopicDatum L a),
    ∃ l r : D.aut →* fixedG L, ∀ x : D.aut,
      x.val * D.s * x.val⁻¹ = (l x).val * D.s ∧
      x.val * D.s * x.val⁻¹ = D.s * (r x).val

end Langlands.Stabilization.Descent
