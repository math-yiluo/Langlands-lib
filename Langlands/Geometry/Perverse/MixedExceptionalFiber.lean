import Langlands.Geometry.Perverse.MixedLocality

/-! # Finite exceptional fibres for mixedness -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

/-- The set of points with no open neighbourhood of mixedness. -/
def mixedExceptional {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (ι : PadicAlgCl ℓ →+* ℂ)
    (K : WeilComplex k ℓ X) : Set X := {x | ¬ WeilMixedNear ι x K}

/-- A finite exceptional fibre disappears wherever the proper direct image is
locally mixed. In particular this applies to the dual of a mixed complex over
the generic point of an integral base. -/
def MixedExceptionalFiberStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ι : PadicAlgCl ℓ →+* ℂ) (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    [IsSeparated (X ↘ Spec (.of k))] (K : WeilComplex k ℓ X),
    IsClosed (mixedExceptional ι K) ∧
    (mixedExceptional ι K = ∅ ↔ WeilMixed ι K) ∧
    ∀ (Y : Scheme.{u}) [Y.Over (Spec (.of k))]
      [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))]
      [IsSeparated (Y ↘ Spec (.of k))] (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsProper f],
      (∀ y : Y, WeilMixedNear ι y ((WeilComplex.derivedLowerShriek k ℓ f).obj K) →
        (mixedExceptional ι K ∩ f ⁻¹' {y}).Finite →
          ∃ V : Y.Opens, y ∈ V ∧ WeilMixed ι ((WeilComplex.upperStar (f ⁻¹ᵁ V).ι).obj K)) ∧
      ∀ [AlgebraicGeometry.IsIntegral Y], WeilMixed ι K →
        (mixedExceptional ι (weilDual K) ∩ f ⁻¹' {genericPoint Y}).Finite →
          genericPoint Y ∉ f '' mixedExceptional ι (weilDual K)

end Langlands.Geometry.Perverse
