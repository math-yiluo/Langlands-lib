import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDerivedJacquetStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetWeightStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvaluation

/-! # Bounds on derived inducing functionals -/

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive _root_.MeasureTheory Module
open scoped _root_.Topology

universe u v b

/-- Continuity of the derived span, and evaluation and integrability estimates
for each derivative word with an adjoint polynomial weight. -/
def JacquetWordBounds : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
    {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ω : Dual ℂ σ.Space) (s : ℝ),
    c.opp = P.coverNbar (MonoidHom.id G) → σ.IsUnitary → SmoothWhittaker c χ σ ω →
    (∀ y ∈ P.positiveConeTranslate s, ∀ F : P.normalizedInductionSmooth σ y,
      Integrable (integrand c χ ω F) c.μ) →
    let D := fun w : List P.zeroLevi.lieAlgebra =>
      ω.comp (iteratedLieDerivativeSmooth (R := P.zeroLevi) (π := σ.toFrechet) w)
    (∀ ℓ ∈ Submodule.span ℂ (Set.range D),
      IsContinuousOnSmoothVectorsFrechet P.zeroLevi σ.toFrechet ℓ) ∧
    ∀ w, ∀ η : Dual ℂ σ.Space,
      η.comp (smoothVectorsFrechet P.zeroLevi σ.toFrechet).subtype = D w →
      (∀ y : P.ComplexDual, Continuous[P.smoothInductionTopology σ y, inferInstance]
        (fun F : P.normalizedInductionSmooth σ y => η (F.val 1))) ∧
      ∀ f ∈ R.adCoeffAlgebra, ∃ r : ℝ, ∀ y ∈ P.positiveConeTranslate r,
        ∀ F : P.normalizedInductionSmooth σ y,
          Integrable (fun n : c.domain => f (n.val⁻¹ * c.long) * integrand c χ η F n) c.μ

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
