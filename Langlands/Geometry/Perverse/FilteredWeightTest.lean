import Langlands.Geometry.Perverse.ArithmeticVanishing
import Langlands.Geometry.Perverse.GeometricTruncation

/-! # Testing weights of filtered perverse objects by morphisms -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- A finite filtration in perverse degree `n`, with arithmetically pure
successive factors in nondecreasing order of weight. -/
def ArithmeticWeightFiltration {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] (ι : PadicAlgCl ℓ →+* ℂ) (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (n : ℤ) (K : Db ℓ X.left) : Prop :=
  let t := middleTStructure ℓ X.left (hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0)
  ∃ (m : ℕ) (F : ℕ → Db ℓ X.left) (a : ℕ → ℝ),
    IsZero (F 0) ∧ F m = K ∧ Monotone a ∧
    (∀ j ≤ m, t.IsLE (F j) n ∧ t.IsGE (F j) n) ∧
    ∀ j < m, ∃ Q : Db ℓ X.left, t.IsLE Q n ∧ t.IsGE Q n ∧ ArithmeticPure ι (a j) X Q ∧
      ∃ (f : F j ⟶ F (j + 1)) (g : F (j + 1) ⟶ Q) (d : Q ⟶ (F j)⟦(1 : ℤ)⟧),
        Triangle.mk f g d ∈ distTriang _

/-- Upper bounds are detected by vanishing of maps to objects of strictly
higher weights, and lower bounds by vanishing from objects of lower weights. -/
def FilteredWeightTestStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom],
    let t := middleTStructure ℓ X.left (hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0)
    ∀ (ι : PadicAlgCl ℓ →+* ℂ) (n : ℤ) (K : Db ℓ X.left), ArithmeticWeightFiltration ι X n K →
      ∀ w : ℝ,
        (ArithmeticWeightLE ι w X K ↔
          ∀ (v : ℝ), w < v → ∀ M : Db ℓ X.left, t.IsGE M n → ArithmeticWeightGE ι v X M →
            ∀ f : K ⟶ M, f = 0) ∧
        (ArithmeticWeightGE ι w X K ↔
          ∀ (v : ℝ), v < w → ∀ M : Db ℓ X.left, t.IsLE M n → ArithmeticWeightLE ι v X M →
            ∀ f : M ⟶ K, f = 0)

end Langlands.Geometry.Perverse
