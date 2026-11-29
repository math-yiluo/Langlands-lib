import Langlands.BaseChange.CentralQuotientFormalDegree
import Langlands.JacquetLanglands.LocalCharacter
import Langlands.JacquetLanglands.RegularElliptic
import Langlands.Representation.Classification.Supercuspidal

/-! # Elliptic orbital integrals of supercuspidal coefficients on `GL_n` -/

namespace Langlands.JacquetLanglands

open Langlands.BaseChange (IsCentralFormalDegree)
open MeasureTheory

/-- The orbital integral of an inverse matrix coefficient of a square-integrable
supercuspidal representation, taken over the full central quotient at a regular
elliptic element `γ`, is its coefficient at the identity times the character
value at `γ⁻¹`, divided by the formal degree for that quotient measure. -/
def GeneralLinearSupercuspidalCoefficientOrbitalStatement.{u, uV} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ), 0 < n →
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    let G := GeneralLinear n F
    let Z := Subgroup.center G
    letI := centralQuotientMeasurableSpace F n
    ∀ (μ : Measure (G ⧸ Z)) [μ.IsHaarMeasure]
      {V : Type uV} [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ G V) (hπ : IsSquareIntegrable π),
      π.IsIrreducible → GeneralLinear.IsSupercuspidal π →
      ∀ (d : ℝ), IsCentralFormalDegree μ π d →
      ∀ γ : G, IsRegularElliptic γ →
      ∃ Θ : ℂ, HasCharacterValue π hπ.isAdmissible γ⁻¹ Θ ∧
        ∀ (v : V) (ℓ : SmoothDual π), ∃ c : G ⧸ Z → ℂ,
          (∀ x : G, c (QuotientGroup.mk x) = ℓ.val (π (x⁻¹ * γ * x)⁻¹ v)) ∧
          Integrable c μ ∧
          ∫ q, c q ∂μ = (d : ℂ)⁻¹ * ℓ.val v * Θ

end Langlands.JacquetLanglands
