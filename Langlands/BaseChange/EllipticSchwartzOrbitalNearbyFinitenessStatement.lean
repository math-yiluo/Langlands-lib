import Langlands.BaseChange.GeneralLinearSchwartzWeights
import Langlands.Group.GL.LocalFieldTopology
import Langlands.JacquetLanglands.EssentiallySquareIntegrable
import Langlands.JacquetLanglands.RegularElliptic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # Finite orbital integrals of the Schwartz majorant near a regular elliptic element -/

open Filter Topology

namespace Langlands.BaseChange

open JacquetLanglands MeasureTheory

/-- Harish-Chandra's convergence of the orbital integrals of the Schwartz majorant
`Ξ (1 + σ)^(-r)` at almost every regular element, in the weak form used near a regular elliptic
element `γ` of `GL_n(F)`: there is a real `r` such that every neighbourhood of `γ` contains an
`x` at which the integral over `gZ ∈ G / Z` of `Ξ(g x g⁻¹) (1 + σ(g x g⁻¹))^(-r)` is finite. Here
`F` is a nonarchimedean local field of characteristic zero, `0 < n`, `G = GL_n(F)` with center
`Z`, `μ` is a Haar measure on `G / Z`, `Ξ = minorSphericalWeight F n` and
`σ = matrixHeight F n` (Clozel 1991, §2, proof of Theorem 2, and Silberger 1979, §4.7). -/
def EllipticSchwartzOrbitalNearbyFinitenessStatement.{u} : Prop :=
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
      ∃ r : ℝ, ∀ U : Set G, IsOpen U → γ ∈ U → ∃ x ∈ U,
        ∫⁻ q, ENNReal.ofReal
          (minorSphericalWeight F n (Quotient.out q * x * (Quotient.out q)⁻¹) *
            (1 + matrixHeight F n (Quotient.out q * x * (Quotient.out q)⁻¹)) ^ (-r)) ∂μ ≠ ⊤

end Langlands.BaseChange
