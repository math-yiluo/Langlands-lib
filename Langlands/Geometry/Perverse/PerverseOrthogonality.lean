import Langlands.Geometry.Perverse.ArithmeticVanishing
import Langlands.Geometry.Perverse.GeometricTruncation

/-! # Arithmetic vanishing across a common perverse degree -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- On maps across a common perverse degree, geometric pullback detects
vanishing. A strict weight gap then forces arithmetic vanishing, including
on the two extremal truncations. -/
def PerverseOrthogonalityStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom],
    let h := hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0
    let t := middleTStructure ℓ X.left h
    let P := pull ℓ X.hom.geometricFiberProj
    ∀ (n : ℤ) (K M : Db ℓ X.left), t.IsLE K n → t.IsGE M n →
      (∀ f : K ⟶ M, P.map f = 0 ↔ f = 0) ∧
      ∀ (ι : PadicAlgCl ℓ →+* ℂ) (v w : ℝ),
        ArithmeticWeightLE ι v X K → ArithmeticWeightGE ι w X M → v < w →
          (∀ f : K ⟶ M, f = 0) ∧
          (∀ f : (t.truncGE n).obj K ⟶ M, f = 0) ∧
          (∀ f : K ⟶ (t.truncLE n).obj M, f = 0) ∧
          (∀ f : (t.truncGE n).obj K ⟶ (t.truncLE n).obj M, f = 0)

end Langlands.Geometry.Perverse
