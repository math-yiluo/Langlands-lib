import Langlands.Geometry.Perverse.ArithmeticExtensions
import Langlands.Geometry.Perverse.PerverseSplitting
import Langlands.Geometry.Perverse.MiddleTruncationProof

/-! # Extension arguments along the perverse truncation filtration -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- The graded factors are the shifted perverse cohomology objects. Any extension
stable property of all the factors holds on the complex and its truncations. -/
def PerverseExtensionsStatement : Prop :=
  ∀ (F : Type u) [Field F] (hF : IsFiniteOrGeometric F)
    (ℓ : ℕ) [Fact ℓ.Prime] (hne : ringChar F ≠ ℓ)
    (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X]
    (p : X ⟶ Spec (.of F)) [LocallyOfFiniteType p] [QuasiCompact p],
    let h := hasMiddleCut F hF ℓ hne X p 0
    let t := middleTStructure ℓ X h
    ∀ K : Db ℓ X,
      (∀ i : ℤ, Nonempty ((t.truncGELE i i).obj K ≅ piece ℓ X h K i)) ∧
        ∀ P : ObjectProperty (Db ℓ X), ExtensionStable P →
          (∀ i : ℤ, P (piece ℓ X h K i)) →
            P K ∧ ∀ n : ℤ, P ((t.truncLE n).obj K) ∧ P ((t.truncGE n).obj K)

end Langlands.Geometry.Perverse
