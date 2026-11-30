import Langlands.BaseChange.GeneralLinearSchwartzWeights
import Langlands.Group.GL.LocalFieldTopology
import Langlands.JacquetLanglands.EssentiallySquareIntegrable
import Langlands.JacquetLanglands.RegularElliptic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # Uniform bound for elliptic orbital integrals of the Schwartz majorant on `GL_n` -/

open Filter Topology

namespace Langlands.BaseChange

open JacquetLanglands MeasureTheory

/-- Harish-Chandra's uniform bound for the orbital integrals of the Schwartz majorant
`Ξ (1 + σ)^(-r)` near a regular elliptic element of `GL_n(F)` (Clozel 1991, §2, Corollary 2, at
a regular elliptic point). Let `F` be a nonarchimedean local field of characteristic zero,
`0 < n`, `G = GL_n(F)` with center `Z`, and `μ` a Haar measure on `G / Z`. For every regular
elliptic `γ` there are a real `r`, an open neighbourhood `U` of `γ` and a finite `B` such that for
every `x ∈ U` the integral over `gZ ∈ G / Z` of `Ξ(g x g⁻¹) (1 + σ(g x g⁻¹))^(-r)` is at most `B`,
with `Ξ = minorSphericalWeight F n` and `σ = matrixHeight F n`. The integrand is evaluated at the
representative `q.out` of `q ∈ G / Z`; it does not depend on the representative. -/
def EllipticSchwartzOrbitalUniformBoundStatement.{u} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ), 0 < n →
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    let G := GeneralLinear n F
    let Z := Subgroup.center G
    letI := centralQuotientMeasurableSpace F n
    ∀ (μ : Measure (G ⧸ Z)) [μ.IsHaarMeasure],
    ∀ γ : G, IsRegularElliptic γ →
      ∃ r : ℝ, ∃ U : Set G, IsOpen U ∧ γ ∈ U ∧ ∃ B : ENNReal, B ≠ ⊤ ∧
        ∀ x ∈ U, ∫⁻ q, ENNReal.ofReal
          (minorSphericalWeight F n (Quotient.out q * x * (Quotient.out q)⁻¹) *
            (1 + matrixHeight F n (Quotient.out q * x * (Quotient.out q)⁻¹)) ^ (-r)) ∂μ ≤ B

end Langlands.BaseChange
