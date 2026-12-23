import Langlands.Endoscopy.Generic.EvenDatum
import Langlands.Endoscopy.Tempered.ExponentialSupportStatement

/-! # The principal torus and the rational even orthogonal character -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Filter NormedSpace HarmonicAnalysis EvenOrthogonal EvenShift
open scoped _root_.Topology

/-- The two middle axes have the same weight. The principal torus acts by
inverse square on the pinned Whittaker argument in exponential coordinates. -/
def EvenDirectionsStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (m : ℕ) (d : Fˣ),
    let G := evenPoints m d
    let U := evenUnipotent m d
    let Q := evenOpposite m d
    ∃ a : Fˣ →* G,
      (∀ (t : Fˣ) (X : Matrix (Index m) (Index m) F) i j,
        ((a t).val.val * X * ((a t)⁻¹).val.val) i j =
          ((t ^ (2 * level i) / t ^ (2 * level j) : Fˣ) : F) * X i j) ∧
      ∀ᶠ X : Matrix (Index m) (Index m) F in 𝓝 0,
        ∀ g : G, g.val.val = exp X → ∀ t : Fˣ,
          let z := a t * g * (a t)⁻¹
          (z ∈ U ↔ ∀ i j, level j ≤ level i → X i j = 0) ∧
          (z ∈ Q ↔ ∀ i j, level i < level j → X i j = 0) ∧
          ∀ (ψ : UnitaryAdditiveCharacter F) (c : Fˣ) (u : U), z = u.val →
            evenWhittaker m d ψ c u = Circle.toUnits (ψ
              ((((t ^ 2)⁻¹ : Fˣ) : F) * ((c : F) * ∑ i : Fin m, X (left i) (next i))))

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.EvenDirectionsStatement
