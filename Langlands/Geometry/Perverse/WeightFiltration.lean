import Langlands.Geometry.Perverse.FilteredWeightTest
import Langlands.Geometry.Perverse.ArithmeticExtensions

/-! # Ordering pure factors in one perverse degree -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- Pure factors in one perverse degree, with no condition on their order. -/
def HasPureFactors {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] (ι : PadicAlgCl ℓ →+* ℂ) (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (n : ℤ) (K : Db ℓ X.left) : Prop :=
  let t := middleTStructure ℓ X.left (hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0)
  let P : ObjectProperty (Db ℓ X.left) := fun A ↦
    t.IsLE A n ∧ t.IsGE A n ∧ ∃ v : ℝ, ArithmeticPure ι v X A
  ∃ m : ℕ, P.extensionProductIter m K

/-- Arithmetic extensions of a lighter pure quotient by a heavier pure
subobject split in the specified perverse degree. -/
def PureExtVanishing {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] (ι : PadicAlgCl ℓ →+* ℂ) (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] (n : ℤ) : Prop :=
  let t := middleTStructure ℓ X.left (hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0)
  ∀ (v w : ℝ), v < w → ∀ A B : Db ℓ X.left,
    t.IsLE A n → t.IsGE A n → t.IsLE B n → t.IsGE B n →
      ArithmeticPure ι v X A → ArithmeticPure ι w X B → ∀ d : A ⟶ B⟦(1 : ℤ)⟧, d = 0

/-- Under arithmetic extension vanishing one can order pure factors by weight,
and the objects admitting such filtrations are stable under extensions. -/
def WeightFiltrationStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (ι : PadicAlgCl ℓ →+* ℂ) (n : ℤ), PureExtVanishing ι X n →
      (∀ K : Db ℓ X.left, HasPureFactors ι X n K ↔ ArithmeticWeightFiltration ι X n K) ∧
        ExtensionStable (ArithmeticWeightFiltration ι X n)

end Langlands.Geometry.Perverse
