import Langlands.Representation.Archimedean.Kostant.ProductGradingHighestWeight
import Langlands.Representation.Archimedean.LinearActionAndDual

set_option autoImplicit false

namespace Langlands.Archimedean.Kostant

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

/-- In the dual of an irreducible highest-weight module, the opposite Borel has the
negative highest weight. The Borel in each factor is ordered by a regular real diagonal. -/
def ProductOppositeDualWeightStatement : Prop :=
  ∀ (I : Type u) [Fintype I] (n : I → ℕ)
    (V : Type v) [AddCommGroup V] [Module ℂ V]
    (ξ : GLProd ℂ n →ₗ⁅ℂ⁆ Module.End ℂ V),
    IsIrreducibleLieRepresentation ξ →
    ∀ (c : ∀ i, Fin (n i) → ℝ), (∀ i, Function.Injective (c i)) →
    ∀ (wt : ∀ i, Fin (n i) → ℂ) (v : V), IsProductHighestWeightVectorFor ξ c wt v →
    ∃ f : Module.Dual ℂ V, f v = 1 ∧
      IsProductHighestWeightVectorFor (contragredientLie ξ) (fun i a => -c i a)
        (fun i a => -wt i a) f

end Langlands.Archimedean.Kostant
