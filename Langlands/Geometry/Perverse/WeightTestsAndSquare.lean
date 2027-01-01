import Langlands.Geometry.Perverse.AffineWeightTests
import Langlands.Geometry.Perverse.ExternalDuality

/-! # Combining the affine tests with the external square -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProEtale.CondensedRing Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ι : PadicAlgCl ℓ →+* ℂ)

/-- The two weight comparisons on the external square of a mixed object. -/
def SquareBounds (k : Type u) [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)] : Prop :=
  letI : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  ∀ (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (K : Db ℓ X.left), ArithmeticMixed ι X K → ∀ v : ℝ,
    let S := externalProduct ℓ (X := X) (Y := X) K K
    (ArithmeticWeightLE ι (2 * v) (X ⨯ X) S ↔ ArithmeticWeightLE ι v X K) ∧
    (ArithmeticWeightGE ι (2 * v) (X ⨯ X) S ↔ ArithmeticWeightGE ι v X K)

lemma doublingMixed_of_square (hw : SquareBounds ι k) :
    DoublingMixed ι k := by
  intro X _ _ _ A B f hA hB
  let : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  have hp : ExternalHeart k ℓ := externalHeart ℓ
  obtain ⟨g, hm, he⟩ := square_arrow hp X A B f
  refine ⟨X ⨯ X, inferInstance, inferInstance, inferInstance, ⟨_, hp X A A⟩, ⟨_, hp X B B⟩,
    g, hm, he, fun v ↦ ?_⟩
  have a := hw X A.obj hA v
  have b := hw X B.obj hB v
  exact ⟨a.1.mpr, b.1.mp, b.2.mpr, a.2.mp⟩

theorem weightSubquotients_of_tests_and_square
    (h : ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
      (ι : PadicAlgCl ℓ →+* ℂ),
      TestVanishing k ℓ ∧ TestDetection ι k ∧ SquareBounds ι k) :
    WeightSubquotientsStatement.{u} := by
  apply weightSubquotients_of_doublingMixed
  intro k _ _ ℓ _ _ ι
  obtain ⟨hz, hd, hw⟩ := h k ℓ ι
  exact ⟨oneSided_of_tests ι hz hd, doublingMixed_of_square ι hw⟩

end Langlands.Geometry.Perverse.WeightAmplification
