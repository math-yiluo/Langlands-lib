import Langlands.Geometry.Perverse.ArithmeticMixed
import Langlands.Geometry.Perverse.ArithmeticVanishing

/-! # Upper weights, ordinary subobjects and truncations -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedCategory.TStructure
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- Upper weight bounds are inherited degree by degree by subobjects or
quotients of ordinary cohomology. In particular both ordinary truncations
preserve the bound. -/
def OrdinaryMixedStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ι : PadicAlgCl ℓ →+* ℂ) (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (w : ℝ) (K : Db ℓ X.left), ArithmeticWeightLE ι w X K →
    (∀ L : Db ℓ X.left, (∀ i : ℤ,
        (∃ f : (ordinary ℓ X.left i).obj L ⟶ (ordinary ℓ X.left i).obj K, Mono f) ∨
        (∃ f : (ordinary ℓ X.left i).obj K ⟶ (ordinary ℓ X.left i).obj L, Epi f)) →
      ArithmeticWeightLE ι w X L) ∧
    ∀ n : ℤ, ∃ (a : ProEtale.boundedConstructible (coeff ℓ X.left) ((t.truncLE n).obj K.obj))
      (b : ProEtale.boundedConstructible (coeff ℓ X.left) ((t.truncGE n).obj K.obj)),
      ArithmeticWeightLE ι w X ⟨_, a⟩ ∧ ArithmeticWeightLE ι w X ⟨_, b⟩

end Langlands.Geometry.Perverse
