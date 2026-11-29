import Langlands.HarmonicAnalysis.UnitConjugation.CentralNilpotentDensityReduction
import Langlands.HarmonicAnalysis.UnitConjugation.FourierStabilityFromOffCone
import Langlands.HarmonicAnalysis.UnitConjugation.LieAlgebraSemisimpleDescent
import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentInvariantSpanReduction
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalDensityReduction

/-! # Regular orbital density from local summability and nilpotent orbital integrals -/

noncomputable section

namespace Langlands.HarmonicAnalysis

open MeasureTheory Module UnitConjugation RegularOrbitalDensityReduction

universe u v

/-- Local summability for regular orbital Fourier transforms, convergence of nilpotent
orbital integrals, and their homogeneity imply regular orbital density. -/
def LieAlgebraRegularOrbitalDensityFromLocalSummabilityStatement : Prop :=
  RegularOrbitalFourierRegularityStatement.{u, v} →
    LieAlgebraNilpotentOrbitalConvergenceStatement.{u, v} →
    LieAlgebraNilpotentOrbitalHomogeneityStatement.{u, v} →
    LieAlgebraRegularOrbitalDensityStatement.{u, v}

/-- The off-cone induction step and the trace-orthogonal homogeneity argument combine
with the three orbital integral inputs. -/
theorem lieAlgebraRegularOrbitalDensityFromLocalSummability :
    LieAlgebraRegularOrbitalDensityFromLocalSummabilityStatement.{u, v} := by
  intro hReg hConv hHom
  have hSpan := lieAlgebraNilpotentInvariantSpanReduction hConv
  have hCentral := lieAlgebraCentralNilpotentDensityReduction lieAlgebraDensityOffCentralNilpotent
  rw [lieAlgebraRegularOrbitalDensityStatement_iff]
  intro F _ _ _ _ _ A _ _ _ _
  suffices hDim : ∀ n, ∀ (B : Type v) [Ring B] [Algebra F B] [FiniteDimensional F B]
      [IsSemisimpleRing B], finrank F B = n → RegularOrbitalDensityFor F B from
    @hDim (finrank F A) A _ _ _ _ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B _ _ _ _ hn
    have hSmall (C : Type v) [Ring C] [Algebra F C] [FiniteDimensional F C] [IsSemisimpleRing C]
        (hC : finrank F C < finrank F B) : RegularOrbitalDensityFor F C :=
      ih (finrank F C) (hn ▸ hC) C rfl
    apply regularOrbitalDensityFor_of_centerOrthogonalDensity hCentral B hSmall
    intro _ _ _ _
    let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
    let : T2Space B := t2Space_of_finiteDimensional F B
    intro R hR β hβ
    by_cases hComm : Subalgebra.center F B = ⊤
    · rw [centerOrthogonalVanishing_eq_zero_of_center_eq_top hSpan hComm hβ, map_zero]
    · refine centerOrthogonalNilpotentInvariant_apply_eq_zero_of_fourier_stable ?_
        hSpan hHom hCentral hSmall hComm hR hβ
      intro _ _ ψ μV γ hγ
      let : MeasurableSpace B := borel _
      let : BorelSpace B := ⟨rfl⟩
      let : MeasurableSpace (centerSubmodule F B) := borel _
      let : BorelSpace (centerSubmodule F B) := ⟨rfl⟩
      obtain ⟨α, _, hα⟩ := exists_centerBump (F := F) (A := B)
      let μz : Measure (centerSubmodule F B) := Measure.addHaar
      have hFourier := fourierStabilityFromOffCone hReg lieAlgebraDensityOffCentralNilpotent
        F B hComm hSmall ψ (traceFormPairing F B) isInvariantPairing_traceFormPairing
        (productHaar μz μV) (extendTest α γ) (hγ.regularOrbitalVanishing α)
      have hRestr := hFourier.centerOrthogonalVanishing_restrict
      rw [restrict_fourier_extendTest] at hRestr
      have hRescale := hRestr.smul (∫ z, α z ∂μz)⁻¹
      rwa [inv_smul_smul₀ (hα μz)] at hRescale

end Langlands.HarmonicAnalysis
