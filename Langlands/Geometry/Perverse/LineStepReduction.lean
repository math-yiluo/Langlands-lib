import Langlands.Geometry.Perverse.DualRealization
import Langlands.Geometry.Perverse.ExternalWeights
import Langlands.Geometry.Perverse.HeartDetectionInduction

/-! # Reduction of perverse weight bounds to detection on a relative line -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    {ι : PadicAlgCl ℓ →+* ℂ}

/-- The criterion on the heart also applies to its realized Weil duals. -/
theorem testDetectionOfHeart
    (h : ∀ (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
      [IsSeparated X.hom], DetectsHeart ι X) : TestDetection ι k := by
  let : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  intro X _ _ _ A
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  have : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  let D : Heart ℓ X.left := ⟨verdierDual ℓ (X := X) A.obj, by
    constructor
    · simpa only [neg_zero] using (middleDuality k ℓ X 0 A.obj).2.2.mp A.property.2
    · simpa only [neg_zero] using (middleDuality k ℓ X 0 A.obj).2.1.mp A.property.1⟩
  obtain ⟨e⟩ := dualRealization X A.obj
  exact ⟨h X A, DetectsUpper.of_iso e (h X D)⟩

/-- External squares reflect both weight bounds on arithmetic mixed complexes. -/
theorem squareBounds (ι : PadicAlgCl ℓ →+* ℂ) (k : Type u) [Field k] [Fintype k]
    [Fact (ringChar k ≠ ℓ)] : SquareBounds ι k := by
  let : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  exact squareBoundsOfDual ι k dualRealization

/-- A relative line induction step suffices at all real weight thresholds. -/
theorem weightSubquotients_of_lineStep
    (h : ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
      (ι : PadicAlgCl ℓ →+* ℂ), LineStep ι k) :
    WeightSubquotientsStatement.{u} := by
  apply weightSubquotients_of_detection_and_square
  intro k _ _ ℓ _ _ ι
  exact ⟨testDetectionOfHeart (detectsHeartOfLineStep (h k ℓ ι)), squareBounds ι k⟩

end Langlands.Geometry.Perverse.WeightAmplification
