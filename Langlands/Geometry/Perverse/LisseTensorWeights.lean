import Langlands.Geometry.Perverse.WeilWeights

/-! # Tensor and internal Hom bounds for a pure lisse factor -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

/-- Tensoring by a punctually pure lisse Weil sheaf translates upper bounds by its weight.
Taking derived internal Hom out of the sheaf translates them by the opposite weight. -/
def LisseTensorWeightsStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (ι : PadicAlgCl ℓ →+* ℂ) (v : ℝ) (L : WeilSheaf k ℓ X) (hL : L.IsLisse),
    L.IsPunctuallyPureOfWeight ι v →
    (L.dual hL).IsPunctuallyPureOfWeight ι (-v) ∧
    ∀ (w : ℝ) (K : WeilComplex k ℓ X), K.IsMixedOfWeightsAtMost ι w →
      ((WeilComplex.tensorLisse L hL).obj K).IsMixedOfWeightsAtMost ι (w + v) ∧
      ∃ H : WeilComplex k ℓ X, H.IsMixedOfWeightsAtMost ι (w - v) ∧
        Nonempty (H.obj ≅ (ProEtaleWeilSheaf.derivedHom k ℓ X K.obj).obj
          (op (WeilSheaf.toComplex.obj L).obj))

end Langlands.Geometry.Perverse
