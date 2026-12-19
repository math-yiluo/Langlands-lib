import Langlands.Geometry.Perverse.FilteredWeightTest
import Langlands.Geometry.Perverse.GeometricSplitting

/-! # Weight bounds on complexes with filtered perverse cohomology -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- Each perverse cohomology object has a finite filtration by pure factors
of nondecreasing weight. No weight value is prescribed. -/
def FilteredPerverseCohomology {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] (ι : PadicAlgCl ℓ →+* ℂ) (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (K : Db ℓ X.left) : Prop :=
  let h := hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0
  ∀ i : ℤ, ArithmeticWeightFiltration ι X 0 ((perverseCohomology ℓ X.left h i).obj K).obj

/-- On a complex with filtered perverse cohomology each weight bound is
equivalent to the graded bounds and passes to both kinds of truncation. -/
def FilteredWeightBoundsStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom],
    let h := hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0
    let t := middleTStructure ℓ X.left h
    ∀ (ι : PadicAlgCl ℓ →+* ℂ) (K : Db ℓ X.left), FilteredPerverseCohomology ι X K →
      ∀ w : ℝ,
        (ArithmeticWeightLE ι w X K ↔ ∀ i : ℤ,
          ArithmeticWeightLE ι (w + i) X ((perverseCohomology ℓ X.left h i).obj K).obj) ∧
        (ArithmeticWeightGE ι w X K ↔ ∀ i : ℤ,
          ArithmeticWeightGE ι (w + i) X ((perverseCohomology ℓ X.left h i).obj K).obj) ∧
        (ArithmeticPure ι w X K ↔ GradedPure ι w X K) ∧
        (ArithmeticWeightLE ι w X K → ∀ n : ℤ, ArithmeticWeightLE ι w X ((t.truncLE n).obj K) ∧
          ArithmeticWeightLE ι w X ((t.truncGE n).obj K)) ∧
        (ArithmeticWeightGE ι w X K → ∀ n : ℤ, ArithmeticWeightGE ι w X ((t.truncLE n).obj K) ∧
          ArithmeticWeightGE ι w X ((t.truncGE n).obj K))

end Langlands.Geometry.Perverse
