import Langlands.Geometry.Perverse.ProjectiveMixedDual

/-! # Mixedness under Verdier duality and the four operations -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

/-- Verdier duality preserves and reflects mixedness. The two direct images
and the two inverse images preserve mixedness. -/
def MixedDualStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ι : PadicAlgCl ℓ →+* ℂ) (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    [IsSeparated (X ↘ Spec (.of k))],
    (∀ K : WeilComplex k ℓ X, WeilMixed ι (weilDual K) ↔ WeilMixed ι K) ∧
    ∀ (Y : Scheme.{u}) [Y.Over (Spec (.of k))]
      [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))]
      [IsSeparated (Y ↘ Spec (.of k))] (f : X ⟶ Y) [f.IsOver (Spec (.of k))]
      [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f],
      letI := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) f
      (∀ K : WeilComplex k ℓ X, WeilMixed ι K →
        WeilMixed ι ((WeilComplex.derivedLowerShriek k ℓ f).obj K) ∧
        WeilMixed ι ((WeilComplex.derivedLowerStar f).obj K)) ∧
      ∀ L : WeilComplex k ℓ Y, WeilMixed ι L →
        WeilMixed ι ((WeilComplex.upperStar f).obj L) ∧
        WeilMixed ι ((WeilComplex.upperShriek f).obj L)

end Langlands.Geometry.Perverse
