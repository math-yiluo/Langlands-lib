import Langlands.Geometry.Perverse.ArithmeticMixed
import Langlands.Geometry.Perverse.PerverseExtensions

/-! # Perverse truncations of mixed arithmetic complexes -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- Middle truncations preserve mixedness. Mixedness is equivalent to
mixedness of every perverse cohomology object. -/
def MixedTruncationStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ι : PadicAlgCl ℓ →+* ℂ) (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom],
    let h := hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0
    let t := middleTStructure ℓ X.left h
    ∀ K : Db ℓ X.left,
      (ArithmeticMixed ι X K → ∀ n : ℤ,
        ArithmeticMixed ι X ((t.truncLE n).obj K) ∧ ArithmeticMixed ι X ((t.truncGE n).obj K)) ∧
      (ArithmeticMixed ι X K ↔ ∀ i : ℤ,
        ArithmeticMixed ι X ((perverseCohomology ℓ X.left h i).obj K).obj)

end Langlands.Geometry.Perverse
