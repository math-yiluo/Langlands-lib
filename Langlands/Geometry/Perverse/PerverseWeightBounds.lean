import Langlands.Geometry.Perverse.ArithmeticVanishing
import Langlands.Geometry.Perverse.MiddleTruncationProof
import Langlands.Geometry.Perverse.TStructureProof

/-! # Reduction of perverse weight estimates to degree zero -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- A weight bound on a complex can be tested on its perverse cohomology and
is preserved by both perverse truncations. -/
def PerverseWeightCriterion (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u})
    [TopologicalSpace.NoetherianSpace X] (h : HasMiddleCut ℓ X 0)
    (P : ℝ → ObjectProperty (Db ℓ X)) : Prop :=
  let t := middleTStructure ℓ X h
  ∀ (w : ℝ) (K : Db ℓ X),
    (P w K ↔ ∀ i : ℤ, P (w + i) ((perverseCohomology ℓ X h i).obj K).obj) ∧
    (P w K → ∀ n : ℤ, P w ((t.truncLE n).obj K) ∧ P w ((t.truncGE n).obj K))

/-- For upper bounds it suffices to take the last perverse cohomology of
a nonpositive complex. For lower bounds the dual first step suffices. -/
def PerverseWeightBoundsStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom],
    let h := hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0
    let t := middleTStructure ℓ X.left h
    ∀ ι : PadicAlgCl ℓ →+* ℂ,
      ((∀ (w : ℝ) (K : Db ℓ X.left), t.IsLE K 0 → ArithmeticWeightLE ι w X K →
        ArithmeticWeightLE ι w X ((t.truncGE 0).obj K)) ↔
          PerverseWeightCriterion ℓ X.left h (fun w ↦ ArithmeticWeightLE ι w X)) ∧
      ((∀ (w : ℝ) (K : Db ℓ X.left), t.IsGE K 0 → ArithmeticWeightGE ι w X K →
        ArithmeticWeightGE ι w X ((t.truncLE 0).obj K)) ↔
          PerverseWeightCriterion ℓ X.left h (fun w ↦ ArithmeticWeightGE ι w X))

end Langlands.Geometry.Perverse
