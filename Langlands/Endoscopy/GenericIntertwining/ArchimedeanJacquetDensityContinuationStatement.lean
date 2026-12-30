import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDerivedJacquetStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetMomentGenerationStatement

/-! # Continuation of shifted Whittaker integrals with a variable density -/

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive _root_.MeasureTheory Module

universe u v b

/-- On a sufficiently deep cone, the family is given by a density on the
cell. Its value at the identity is a finite analytic combination of forms
and there it restricts to a continuous derived form on smooth vectors. -/
def HasJacquetDensity {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] {R : RealReductiveGroup 𝔸 G}
    {P : ParabolicPair R} {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ)
    {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} (ω : Dual ℂ σ.Space)
    {s : ℝ} {j : ℕ} (L : ShiftedDual σ s j) : Prop :=
  ∃ K : P.ComplexDual → c.domain → Dual ℂ σ.Space,
    (fun y => K y 1) ∈ Submodule.span ℂ {f : P.ComplexDual → Dual ℂ σ.Space |
      ∃ (a : P.ComplexDual → ℂ) (η : Dual ℂ σ.Space),
        Differentiable ℂ a ∧ f = fun y => a y • η} ∧
    ∃ r : ℝ, ∀ x : P.positiveConeTranslate s, x.val ∈ P.positiveConeTranslate r →
      let y := x.val + P.determinantShift j
      let η := (K y 1).comp (smoothVectorsFrechet P.zeroLevi σ.toFrechet).subtype
      (∀ v ∈ smoothVectorsFrechet P.zeroLevi σ.toFrechet, Continuous fun n => K y n v) ∧
      IsContinuousOnSmoothVectorsFrechet P.zeroLevi σ.toFrechet η ∧
      η ∈ Submodule.span ℂ (Set.range fun w : List P.zeroLevi.lieAlgebra =>
        ω.comp (iteratedLieDerivativeSmooth (R := P.zeroLevi) (π := σ.toFrechet) w)) ∧
      ∀ F : P.normalizedInductionSmooth σ y,
        let k := fun n : c.domain => integrand c χ (K y n) F n
        Integrable k c.μ ∧ L x F = ∫ n, k n ∂c.μ

/-- The ordinary Whittaker law and a common convergence cone for derived
forms give scalar continuation of a family with such a density. -/
def JacquetDensityContinuation : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup 𝔸 G} (B P : ParabolicPair R)
    {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ω : Dual ℂ σ.Space)
    (s t : ℝ) (j : ℕ) (L : ShiftedDual σ s j),
    GenericCell B P c χ → DerivedJacquetCone c χ σ ω t → HasJacquetDensity c χ ω L →
    (∀ x : P.positiveConeTranslate s, ∀ (u : U) F,
      L x (Ind P σ (x.val + P.determinantShift j) u F) = (χ u : ℂ) * L x F) →
    ShiftedContinues t L

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
