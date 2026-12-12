import Langlands.Representation.RealReductive.ConstantTermXiEstimateStatement
import Langlands.Representation.RealReductive.InnerType
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Constant terms of centrally finite differential families -/

set_option autoImplicit false

open MeasureTheory UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace Langlands.RealReductive

open RealReductiveGroup

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- The order-zero polynomial decay estimates relative to the spherical function. -/
def RealReductiveGroup.RapidXiDecay (d : R.IwasawaCoordinates) (f : R.zeroGroup → ℂ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → ∃ B : ℝ, 0 ≤ B ∧ ∀ g : R.zeroGroup,
    ‖f g‖ ≤ B * (sphericalXi d (g : G) * (1 + R.cartanLength (g : G)) ^ (-r))

namespace ParabolicPair

variable (P : ParabolicPair R)

/-- The argument of a constant-term integrand, in the order `n m exp Y`. -/
noncomputable def nilradicalTranslate (m : P.leviGroup.zeroGroup) (Y : P.splitZeroPart)
    (n : P.nilradicalSubgroup) : R.zeroGroup :=
  ⟨(n : G), P.nilradicalSubgroup_le_zeroGroup n.2⟩ *
    (P.leviZeroToSlice m : R.zeroGroup) * (P.splitZeroExp Y : R.zeroGroup)

local notation "Ug" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra

/-- Under the spherical function estimate, all constant terms of a centrally finite
rapidly decreasing differential family vanish along a nontrivial split zero part. -/
def ParabolicFamilyConstantTermStatement : Prop :=
  ConstantTermXiEstimateStatement.{u,v} → R.IsInnerType →
  ∀ (d : R.IwasawaCoordinates) [MeasurableSpace P.nilradicalSubgroup]
    [BorelSpace P.nilradicalSubgroup] (μN : Measure P.nilradicalSubgroup) [μN.IsHaarMeasure]
    (I : Ideal R.envelopingCenter), Module.Finite ℂ (R.envelopingCenter ⧸ I) →
    ∀ (F : Ug →ₗ[ℂ] (R.zeroGroup → ℂ)), (∀ z ∈ I, ∀ b : Ug, F (z.val * b) = 0) →
    (∀ b, Continuous (F b)) → (∀ b, RapidXiDecay d (F b)) →
    (∀ (X : R.lieAlgebra) (hX : X ∈ R.lieZeroGroup) (b : Ug) (g : R.zeroGroup) (t : ℝ),
      HasDerivAt (fun s : ℝ => F b (g * ⟨R.exp (s • X), hX s⟩))
        (F (ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X) * b) (g * ⟨R.exp (t • X), hX t⟩)) t) →
    ∀ H : P.splitZeroPart, H ≠ 0 → ∀ (b : Ug) (m : P.leviGroup.zeroGroup) (Y : P.splitZeroPart),
      Integrable (fun n => F b (P.nilradicalTranslate m Y n)) μN ∧
      ∫ n, F b (P.nilradicalTranslate m Y n) ∂μN = 0

end ParabolicPair

end Langlands.RealReductive
