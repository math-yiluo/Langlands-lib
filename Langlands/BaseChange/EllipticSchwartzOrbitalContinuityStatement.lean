import Langlands.BaseChange.GeneralLinearSchwartzWeights
import Langlands.Group.GL.LocalFieldTopology
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Basic
import Langlands.JacquetLanglands.EssentiallySquareIntegrable
import Langlands.JacquetLanglands.RegularElliptic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Local boundedness and continuity of elliptic orbital integrals of Schwartz functions -/

open Filter Topology

namespace Langlands.BaseChange

open JacquetLanglands MeasureTheory

/-- Harish-Chandra's convergence of orbital integrals on the Schwartz space at regular elliptic
elements of `GL_n(F)` (Clozel 1991, §2, Theorem 2 and Proposition 2), in the form of local
boundedness and continuity. Let `F` be a nonarchimedean local field of characteristic zero,
`0 < n`, `G = GL_n(F)` with center `Z`, and `μ` a Haar measure on `G / Z`. Let `f` be in the
Harish-Chandra Schwartz space of `G`, described by the weight `minorSphericalWeight` and the
height `matrixHeight`, and let `γ` be regular elliptic. For `x ∈ G` let `o x` be the function
`gZ ↦ f(g x g⁻¹)` on `G / Z`. On some open neighbourhood `U` of `γ` every `o x` is
`μ`-integrable with `∫ |o x| dμ` bounded uniformly in `x ∈ U`, and `x ↦ ∫ o x dμ` is continuous
at `γ`. -/
def EllipticSchwartzOrbitalContinuityStatement.{u} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ), 0 < n →
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    let G := GeneralLinear n F
    let Z := Subgroup.center G
    letI := centralQuotientMeasurableSpace F n
    ∀ (μ : Measure (G ⧸ Z)) [μ.IsHaarMeasure],
    ∀ f ∈ HarishChandraSchwartz.schwartzSubmodule (minorSphericalWeight F n) (matrixHeight F n),
    ∀ γ : G, IsRegularElliptic γ →
      ∃ o : G → G ⧸ Z → ℂ,
        (∀ x g : G, o x (QuotientGroup.mk g) = f (g * x * g⁻¹)) ∧
        ∃ U : Set G, IsOpen U ∧ γ ∈ U ∧ ∃ B : ℝ,
          (∀ x ∈ U, Integrable (o x) μ ∧ ∫ q, ‖o x q‖ ∂μ ≤ B) ∧
          Tendsto (fun x => ∫ q, o x q ∂μ) (𝓝 γ) (𝓝 (∫ q, o γ q ∂μ))

end Langlands.BaseChange
