import Langlands.Endoscopy.Weighted.TwistedWeightLimit
import Langlands.Endoscopy.Weighted.LogIntegrals

/-! # Evaluating modified weights on a regular spectral line -/

noncomputable section
open Classical Filter Topology Module

namespace Langlands.Endoscopy.Weighted.ChamberWeight
open GMFamily

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The homogeneous term of the numerator at the order of the pole. -/
def ray (R : Finset E) (a : Submodule ℝ E) (Λ : StrongDual ℝ a) (H : Finset E → a) : ℂ :=
  let n := finrank ℝ (relativeSpace R a)
  (n.factorial : ℂ)⁻¹ * ∑ P ∈ parabolics R a,
    (-(Complex.I * (Λ (H P) : ℂ))) ^ n * (theta a P Λ)⁻¹

/-- Neither the height differences nor their coordinates need have a fixed sign. -/
def RayStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    (weightRegular R a).Nonempty ∧
    ∀ (H : Finset E → a), IsFamily R a (heightFamily a H) →
      Tendsto (cM R a (heightFamily a H)) (𝓝[weightRegular R a] 0) (𝓝 (twistedWeight R a H)) ∧
      ∀ Λ ∈ weightRegular R a, ∀ (z : a) (G : Finset E → a),
        (∀ P ∈ parabolics R a, H P = z + G P) → twistedWeight R a H = ray R a Λ G

/-- A fixed list of logarithms works for all specializations. Each product is
indexed by an ordered tuple, so repeated factors are allowed. -/
def LogStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ (Ω : Type) [Fintype Ω] (Y : Finset E → Ω → a),
      let n := finrank ℝ (relativeSpace R a)
      ∃ c : (Fin n → Ω) → ℂ, ∀ (x : Ω → ℝ) (H : Finset E → a) (z : a),
        IsFamily R a (heightFamily a H) →
        (∀ P ∈ parabolics R a, H P = z + ∑ ω, Real.log (x ω) • Y P ω) →
        twistedWeight R a H = ∑ j : Fin n → Ω,
          c j * (logWeight (fun _ => false) (x ∘ j) : ℂ)

def ChamberWeightStatement : Prop := RayStatement.{u} ∧ LogStatement.{u}

end Langlands.Endoscopy.Weighted.ChamberWeight
