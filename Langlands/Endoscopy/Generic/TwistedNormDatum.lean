import Langlands.Endoscopy.Generic.ChartLinear
import Langlands.Endoscopy.Generic.TwistedNormClosed
import Langlands.BaseChange.RegularMatrixCentralizerAlgebraStatement

/-! # Normalized transfer data on separable matrix norm fibers -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis Tempered TraceFormula Filter QuotientIntegration BaseChange
open scoped _root_.Topology
universe i r f x h

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

set_option maxHeartbeats 800000 in
/-- Normalized data exist for each factor. Every normalized choice on these
fibers gives distributions and eventually linear sums on tensor lifts. -/
def TwistedNormDatumStatement : Prop :=
  ∀ {E : Type} [NontriviallyNormedField E] [CharZero E] [CompleteSpace E]
    [ValuativeRel E] [IsNonarchimedeanLocalField E] (n : ℕ),
    let G := GeneralLinear n E
    letI : MeasurableSpace G := _root_.borel G
    letI : BorelSpace G := ⟨rfl⟩
    ∀ (θ : G ≃ₜ* G) (dg : Measure G) [dg.IsHaarMeasure], Function.Involutive θ →
    let ϑ := θ.toMulEquiv.toMonoidHom
    ∀ {I : Type i} (N : I → G → Prop),
      (∀ i, (∃ x, N i x) → ∃ z, N i z ∧ (z * θ z).val.charpoly.Separable ∧
        ∀ y, N i y ↔ (y * θ y).val.charpoly = (z * θ z).val.charpoly) →
      (∀ Δ : I → G → ℂ, ∃ D : TwistedTransferDatum.{0,i,0} G ϑ I,
        D.factor = Δ ∧ IsClassSystem ϑ N D.rep ∧ D.IsNormalized dg) ∧
      ∀ D : TwistedTransferDatum.{0,i,r} G ϑ I, IsClassSystem ϑ N D.rep → D.IsNormalized dg →
        let Z := fun (i : I) (φ : SchwartzBruhat G) => ∑ j, D.factor i (D.rep i j) *
          twistedOrbitalIntegral ϑ (D.rep i j) (D.quotientMeasure (D.rep i j)) φ
        (∃ B : I → Distribution G, ∀ i φ, B i φ = Z i φ) ∧
        ∀ {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
          {X : Type x} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
          [TopologicalSpace X] [IsModuleTopology F X] {H : Type h} [TopologicalSpace H] [T2Space H]
          (e : OpenPartialHomeomorph X H)
          (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G)
          (u : SchwartzBruhat G) (d : ℕ) (t : ℕ → Fˣ),
          0 ∈ e.source → Tendsto (fun l => (t l : F)) atTop (𝓝 0) →
          EventuallyLinear (fun l i φ => Z i (tensorLift e P u (regularDilation d (t l) φ)))

end Langlands.Endoscopy.Generic
