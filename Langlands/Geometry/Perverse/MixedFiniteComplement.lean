import Langlands.Geometry.Perverse.FiniteWeightDetection
import WeilConjectures.WeilSheaf.VerdierDualLocalization

/-! # Mixedness with a relatively finite exceptional set -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

/-- Verdier duality on an open and detection of mixedness by restriction
and compact direct image when the closed complement is finite over the base. -/
def MixedFiniteComplementStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ι : PadicAlgCl ℓ →+* ℂ) (U X : Scheme.{u}) [U.Over (Spec (.of k))] [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (U ↘ Spec (.of k))] [QuasiCompact (U ↘ Spec (.of k))]
    [IsSeparated (U ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
    (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (Spec (.of k))]
    (K : WeilComplex k ℓ X),
    Nonempty ((WeilComplex.upperStar j).obj (weilDual K) ≅
      weilDual ((WeilComplex.upperStar j).obj K)) ∧
    ∀ (Z Y : Scheme.{u}) [Z.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
      [LocallyOfFiniteType (Z ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
      [QuasiCompact (Y ↘ Spec (.of k))] [IsSeparated (Y ↘ Spec (.of k))]
      (i : Z ⟶ X) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
      (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsSeparated f] [LocallyOfFiniteType f]
      [QuasiCompact f] [IsFinite (i ≫ f)], IsCompl (Set.range j.base) (Set.range i.base) →
      (∀ a b : ℝ, ((WeilComplex.upperStar j).obj K).IsMixedOfWeightsAtMost ι a →
        ((WeilComplex.derivedLowerShriek k ℓ f).obj K).IsMixedOfWeightsAtMost ι b →
        K.IsMixedOfWeightsAtMost ι (max (a + 1) b)) ∧
      (WeilMixed ι K ↔ WeilMixed ι ((WeilComplex.upperStar j).obj K) ∧
        WeilMixed ι ((WeilComplex.derivedLowerShriek k ℓ f).obj K)) ∧
      ∀ [IsProper f], WeilMixed ι (weilDual K) ↔
        WeilMixed ι (weilDual ((WeilComplex.upperStar j).obj K)) ∧
        WeilMixed ι (weilDual ((WeilComplex.derivedLowerShriek k ℓ f).obj K))

end Langlands.Geometry.Perverse
