import Langlands.Geometry.Perverse.ArithmeticVanishing

/-! # Exactness of Weil realization and extensions of arithmetic complexes -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- A property that contains zero and is stable under isomorphisms and extensions. -/
def ExtensionStable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C]
    [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    (P : ObjectProperty C) : Prop :=
  P.ContainsZero ∧ P.IsClosedUnderIsomorphisms ∧ P.IsTriangulatedClosed₂

/-- Weil realization admits a triangulated structure. Arithmetic upper and lower
weight bounds, and their conjunction at the same weight, are stable under extensions. -/
def ArithmeticExtensionsStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom],
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
    letI : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
    letI : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
    (∃ _ : (weilRealization k ℓ X).CommShift ℤ, (weilRealization k ℓ X).IsTriangulated) ∧
      ∀ (ι : PadicAlgCl ℓ →+* ℂ) (w : ℝ),
        ExtensionStable (ArithmeticWeightLE ι w X) ∧
        ExtensionStable (ArithmeticWeightGE ι w X) ∧
        ExtensionStable (ArithmeticPure ι w X)

end Langlands.Geometry.Perverse
