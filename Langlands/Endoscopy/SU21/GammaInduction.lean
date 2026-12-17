import Langlands.Endoscopy.SU21.NormSign
import Langlands.Endoscopy.SU21.TraceFourier

/-! # Induction of the Tate gamma factor through a quadratic field extension -/

noncomputable section

open Langlands.HarmonicAnalysis Langlands.LocalClassField
open scoped Topology

namespace Langlands.Endoscopy.SU21

universe u v

/-- The quadratic induction formula used at twice the spectral parameter
in the calculation of the local coefficient. -/
def GammaInductionStatement {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    (TF : F.TopologicalData) (TE : E.TopologicalData)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    [Algebra.IsQuadraticExtension F.Carrier E.Carrier] : Prop :=
  letI := TF.topology
  letI := TE.topology
  letI := TF.valuativeRel
  letI := TE.valuativeRel
  letI := TF.localField
  letI := TE.localField
  letI : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  letI : CharZero E.Carrier := Algebra.charZero_of_charZero (Padic p) E.Carrier
  letI : FiniteDimensional F.Carrier E.Carrier := Module.Finite.right (Padic p) F.Carrier E.Carrier
  letI := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  letI := LocalFieldTopology.totallyDisconnectedSpace E.Carrier
  letI := borel F.Carrier
  letI := borel E.Carrier
  letI : BorelSpace F.Carrier := ⟨rfl⟩
  letI : BorelSpace E.Carrier := ⟨rfl⟩
  ∀ [IsModuleTopology F.Carrier E.Carrier] (ψ : UnitaryAdditiveCharacter F.Carrier)
    (dx : AdditiveHaarMeasure F.Carrier) (dz : AdditiveHaarMeasure E.Carrier)
    (η ξ : Quasicharacter F.Carrier),
    IsSelfDual ψ dx → IsSelfDual (TF.traceCharacter TE ψ) dz →
    IsNormSign E.Carrier η → (∀ a, ‖(ξ a : ℂ)‖ = 1) →
    let γE := TateRecovery.tateGamma TE (ξ.comp (localNorm TF TE)) (TF.traceCharacter TE ψ) dz
    let γF := fun κ => TateRecovery.tateGamma TF κ ψ dx
    let P := fun t : ℂ => quadraticLambda TF η ψ dx * γE t = γF ξ t * γF (ξ * η) t
    (∀ t : ℂ, 0 < t.re → t.re < 1 → P t) ∧ ∀ t : ℂ, ∀ᶠ z in 𝓝[≠] t, P z

end Langlands.Endoscopy.SU21
