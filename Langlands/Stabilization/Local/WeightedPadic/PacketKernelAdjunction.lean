import Langlands.Stabilization.Local.WeightedPadic.PacketAsymptotics
import Langlands.Analysis.Local.CentralQuotientOrbitalMeasure

/-! # Reversing the tests in a truncated ordinary packet kernel -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- Inversion on cosets and conjugation move the packet to the second slot.
The outer integral uses the transported measure, and continuous compactly
supported cutoffs give integrability. -/
def PacketKernelAdjunction : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X : SourceSpace F),
    AdmissibleCharacter X → ∀ P : Projection X, IsPacket X P →
    ∀ h f : SchwartzBruhat (rationalPoints X.G),
      (∀ q, Integrable (packetKernel X P h f q) X.D.dg) ∧
      ∀ (S : Subgroup (rationalPoints X.G)) (le : S ≤ fixedCenter X) (m : OrbitMeasure X.D.dg S),
        letI : MeasurableSpace (rationalPoints X.G ⧸ S) := borel _
        let e := Induction.quotientInversion S
        let K := fun q => ∫ y, packetKernel X P h f (leftQuotientProjection le q) y ∂X.D.dg
        ∃ H : (rationalPoints X.G ⧸ S) → ℂ, Continuous H ∧
          (∀ x, H (QuotientGroup.mk x) = ∫ y, star (f y) *
            ((X.D.ω x : ℂ) * P.value h ((rationalTwist X.α).conj x y)) ∂X.D.dg) ∧
          (∀ q, K q = star (H (e q))) ∧
          ∀ κ : LeftQuotient S → ℂ,
            (Continuous κ → HasCompactSupport κ → Integrable (fun q => κ q * K q) m.ν) ∧
            (∫ q, κ q * K q ∂m.ν) =
              star (∫ t, star (κ (e.symm t)) * H t ∂m.ν.map e)

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
