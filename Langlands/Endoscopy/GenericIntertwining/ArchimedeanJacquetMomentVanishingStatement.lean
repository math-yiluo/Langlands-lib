import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylMoment
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlatDerivative

/-! # Annihilation of determinant moments by twisted derivatives -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive _root_.MeasureTheory

universe u v b

/-- Determinant moments are generalized Whittaker functionals with a weight
bound uniform in the induction exponent on the shifted convergence locus. -/
def JacquetMomentVanishing : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup 𝔸 G}
    (P : ParabolicPair R) (j : ℕ) (D : R.lieAlgebra), ∃ m : ℤ,
    ∀ (B : ParabolicPair R) {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ)
      (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ω : Module.Dual ℂ σ.Space)
      (x : P.ComplexDual),
      GenericCell B P c χ → σ.IsUnitary → SmoothWhittaker c χ σ ω →
      (∀ F : P.normalizedInductionSmooth σ x, Integrable (integrand c χ ω F) c.μ) →
      ∀ (e : P.nilradicalCoeffSpace j)
        (F : P.normalizedInductionSmooth σ (x + P.determinantShift j)),
        Integrable (fun n : c.domain =>
          e.val (n.val⁻¹ * c.long) * integrand c χ ω F n) c.μ ∧
        ∀ {r : ℕ} (X : Fin r → R.lieAlgebra) (w : Fin r → ℤ)
          (a : Fin r → ℝ → U) (ψ : Fin r → ℂ),
          (∀ i, ⁅D, X i⁆ = (w i : ℝ) • X i) →
          (∀ i t, (a i t : G) = R.exp (t • X i)) →
          (∀ i, HasDerivAt (fun t => (χ (a i t) : ℂ)) (ψ i) 0) →
          ∀ l : List (Fin r), m < (l.map w).sum →
            let H := l.foldr (fun i H =>
              indDerivative σ (x + P.determinantShift j) (X i) H - ψ i • H) F
            (∫ n : c.domain, e.val (n.val⁻¹ * c.long) * integrand c χ ω H n ∂c.μ) = 0

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
