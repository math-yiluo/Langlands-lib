import Langlands.Geometry.Perverse.WeilWeights
import WeilConjectures.DeligneLaumon.Reduction.DirectImage

/-! # Mixed Weil complexes and localization -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

/-- A single upper weight bound for the ordinary cohomology sheaves after
subtracting their cohomological degrees. -/
def WeilMixed {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (ι : PadicAlgCl ℓ →+* ℂ) :
    ObjectProperty (WeilComplex k ℓ X) :=
  fun K ↦ ∃ w : ℝ, K.IsMixedOfWeightsAtMost ι w

/-- Triangulated and retract closure, detection on a complementary pair and
stability under direct image with compact supports. -/
def WeilMixedStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ι : PadicAlgCl ℓ →+* ℂ) (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    [QuasiSeparated (X ↘ Spec (.of k))],
    (WeilMixed (k := k) (X := X) ι).IsTriangulated ∧
    (WeilMixed (k := k) (X := X) ι).IsStableUnderRetracts ∧
    (∀ (U Z : Scheme.{u}) [U.Over (Spec (.of k))] [Z.Over (Spec (.of k))]
      [LocallyOfFiniteType (U ↘ Spec (.of k))] [LocallyOfFiniteType (Z ↘ Spec (.of k))]
      (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (Spec (.of k))]
      (i : Z ⟶ X) [IsClosedImmersion i] [i.IsOver (Spec (.of k))],
      IsCompl (Set.range j.base) (Set.range i.base) → ∀ K : WeilComplex k ℓ X,
        WeilMixed ι K ↔ WeilMixed ι ((WeilComplex.upperStar j).obj K) ∧
          WeilMixed ι ((WeilComplex.upperStar i).obj K)) ∧
    ∀ (Y : Scheme.{u}) [Y.Over (Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
      [QuasiCompact (Y ↘ Spec (.of k))] [IsSeparated (Y ↘ Spec (.of k))]
      (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsSeparated f] [LocallyOfFiniteType f]
      [QuasiCompact f] (K : WeilComplex k ℓ X),
      WeilMixed ι K → WeilMixed ι ((WeilComplex.derivedLowerShriek k ℓ f).obj K)

end Langlands.Geometry.Perverse
