import Langlands.BaseChange.CentralQuotientFormalDegree
import Langlands.BaseChange.KappaLift
import Langlands.JacquetLanglands.RegularElliptic
import Langlands.Representation.Classification.Supercuspidal

/-! # The determinant-weighted elliptic orbital integral of a supercuspidal coefficient -/

namespace Langlands.BaseChange

open MeasureTheory JacquetLanglands

/-- The supercuspidal Schur integral on the central quotient gives the value of the
character twisted by a determinant intertwiner at a regular elliptic element.
The weight is inverse to the determinant character in the intertwining relation. -/
def KappaSupercuspidalCoefficientOrbitalStatement.{u, uV} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ), 0 < n →
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    let G := GeneralLinear n F
    let Z := Subgroup.center G
    letI := centralQuotientMeasurableSpace F n
    ∀ (μ : Measure (G ⧸ Z)) [μ.IsHaarMeasure] (κ : Fˣ →* Circle), IsLocallyConstant κ →
      (∀ z : Z, κ (GeneralLinear.determinant z.val) = 1) →
      ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
        (hπ : GeneralLinear.IsSupercuspidal π), π.IsIrreducible →
        ∀ (d : ℝ), IsCentralFormalDegree μ π d →
        ∀ (A : Module.End ℂ V), IsKappaIntertwiner κ π A →
        ∀ γ : G, IsRegularElliptic γ →
          ∃ Θ : ℂ, HasTwistedCharacterValue π hπ.1 A γ Θ ∧
            ∀ (v : V) (ℓ : SmoothDual π), ∃ c : G ⧸ Z → ℂ,
              (∀ x : G, c (QuotientGroup.mk x) =
                (κ (GeneralLinear.determinant x) : ℂ)⁻¹ * ℓ.val (π (x⁻¹ * γ * x) (A v))) ∧
              Integrable c μ ∧ ∫ q, c q ∂μ = (d : ℂ)⁻¹ * ℓ.val v * Θ

end Langlands.BaseChange
