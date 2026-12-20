import Langlands.Geometry.Perverse.WeilMixed
import WeilConjectures.WeilSheaf.UpperStarLowerStarAdjunction

/-! # Detection of upper weight bounds by finite direct image -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

/-- Pullback preserves upper weight bounds. For finite maps the counit
on Weil sheaves is epic, and derived pushforward detects each upper bound. -/
def FiniteWeightDetectionStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ι : PadicAlgCl ℓ →+* ℂ) (X Y : Scheme.{u}) [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    [QuasiCompact (Y ↘ Spec (.of k))] [QuasiSeparated (Y ↘ Spec (.of k))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))],
    (∀ (K : WeilComplex k ℓ Y) (w : ℝ), K.IsMixedOfWeightsAtMost ι w →
      ((WeilComplex.upperStar f).obj K).IsMixedOfWeightsAtMost ι w) ∧
    ∀ [IsFinite f],
      (∀ G : WeilSheaf k ℓ X, Epi ((WeilSheaf.upperStarLowerStarAdjunction f).counit.app G)) ∧
      (∀ (K : WeilComplex k ℓ X) (w : ℝ),
        ((WeilComplex.derivedLowerStar f).obj K).IsMixedOfWeightsAtMost ι w ↔
          K.IsMixedOfWeightsAtMost ι w) ∧
      ∀ K : WeilComplex k ℓ X, WeilMixed ι ((WeilComplex.derivedLowerStar f).obj K) ↔ WeilMixed ι K

end Langlands.Geometry.Perverse
