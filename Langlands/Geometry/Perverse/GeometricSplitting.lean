import Langlands.Geometry.Perverse.ArithmeticWeights
import Langlands.Geometry.Perverse.GeometricTruncation
import Langlands.Geometry.Perverse.PerverseSplitting

/-! # Geometric splitting from purity of the perverse cohomology objects -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- Arithmetic purity of perverse cohomology, with the degree added to the weight. -/
def GradedPure {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] (ι : PadicAlgCl ℓ →+* ℂ) (w : ℝ) (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (K : Db ℓ X.left) : Prop :=
  let h := hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0
  ∀ i : ℤ, ArithmeticPure ι (w + i) X ((perverseCohomology ℓ X.left h i).obj K).obj

/-- Graded purity implies arithmetic purity of the complex and its truncations.
Over the algebraic closure the successive connecting maps vanish and the complex
splits as a finite direct sum of shifted perverse cohomology objects. -/
def GeometricSplittingStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom],
    letI : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
    let Y := geometricFiberOver X
    let h := hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0
    let h' := hasMiddleCut (AlgebraicClosure k)
      (.inr ⟨k, inferInstance, inferInstance, inferInstance, inferInstance⟩) ℓ Fact.out Y.left Y.hom 0
    let t := middleTStructure ℓ X.left h
    ∀ (ι : PadicAlgCl ℓ →+* ℂ) (w : ℝ) (K : Db ℓ X.left), GradedPure ι w X K →
      let L : Db ℓ Y.left := (pull ℓ X.hom.geometricFiberProj).obj K
      ArithmeticPure ι w X K ∧
      (∀ n : ℤ, ArithmeticPure ι w X ((t.truncLE n).obj K) ∧
        ArithmeticPure ι w X ((t.truncGE n).obj K)) ∧
      VanishingSteps ℓ Y.left h' L ∧
      ∀ a b : ℤ, ge ℓ X.left a K → le ℓ X.left b K →
        Nonempty (L ≅ ⨁ fun j : Set.Icc a b ↦ piece ℓ Y.left h' L j.val)

end Langlands.Geometry.Perverse
