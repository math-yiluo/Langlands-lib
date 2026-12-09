import Langlands.BaseChange.CompactJacquetChamberTrace
import Langlands.BaseChange.CompactJacquetProductChamber
import Langlands.BaseChange.ExternalTensorCharacterFunction
import Langlands.BaseChange.KappaRefinedJacquetTensor

/-! # The product slope chamber formula for tensor characters -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open Correspondence GeneralLinear Geometric HarmonicAnalysis JacquetLanglands MeasureTheory
  RankinSelberg TraceFormula TwistedVanDijk Unramified
open scoped BigOperators

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

universe u uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {k n : ℕ}
  (r : Fin k → ℕ) (hr : ∑ i, (r i + 1) = n + 1)

local notation "B" => succBlockShape r hr
local notation "T" => LocalFieldData.ofInstances F.Carrier

variable (S : BlockRefinement (succBlockShape r hr)) (κ : F.Carrierˣ →* Circle)
  (R : ∀ i : Fin k, Rep.{uV} ℂ (GeneralLinear (r i + 1) F.Carrier))
  (A : ∀ i, Module.End ℂ (R i)) (hA : ∀ i, IsKappaIntertwiner κ (R i).ρ (A i))

local notation "πprod" => FiniteTensor.external (fun i => Rep.ρ (R i))
local notation "A₀" => PiTensorProduct.map A
local notation "ρᵢJ" => fun i : Fin k => LocalFieldData.normalizedJacquet T (S i) (Rep.ρ (R i))
local notation "AᵢJ" => fun i : Fin k => kappaNormalizedJacquetEnd (F := F.Carrier)
  (S i) (ρ := Rep.ρ (R i)) (κ := κ) (A := A i) (hA i)
local notation "ρJ" => MonoidHom.comp (LocalFieldData.normalizedRefinedJacquet T B S πprod)
  (MulEquiv.toMonoidHom (refinedLeviEquiv F.Carrier B S))
local notation "AJ" => kappaRefinedJacquetEnd B S κ (kappaExternalTensor_covariance B κ R A hA)
local notation "ν" => fun i : Fin k => orbitalDescentLeviHaar F.Carrier (S i)

/-- The product densities represent the outer tensor character and its normalized refined
Jacquet character. The product chamber identity uses those densities with the Haar
measures giving the integral Levi subgroups volume one. -/
def CompactJacquetExternalChamberStatement : Prop :=
  Continuous κ →
  ∀ (hρ : ∀ i, IsAdmissible (Rep.ρ (R i))) (hJ : ∀ i, IsAdmissible (ρᵢJ i))
    (hRef : IsAdmissible ρJ)
    (Θ : ∀ i : Fin k, GeneralLinear (r i + 1) F.Carrier → ℂ)
    (Ξ : ∀ i : Fin k, (S i).Levi F.Carrier → ℂ),
    (∀ i, IsTwistedCharacterFunction (Rep.ρ (R i)) (hρ i) (A i) (Θ i)) →
    (∀ i : Fin k, IsTwistedCharacterFunction (G := (S i).Levi F.Carrier)
      (V := (S i).JacquetModule (R i).ρ) (ρᵢJ i) (hJ i) (AᵢJ i) (Ξ i)) →
    (∀ (i : Fin k) (g : GeneralLinear (r i + 1) F.Carrier),
      IsRegularSemisimple g → ∀ᶠ x in nhds g, Θ i x = Θ i g) →
    (∀ (i : Fin k) (m : (S i).Levi F.Carrier),
      (∀ j : Fin (S i).length, IsRegularSemisimple (m j)) →
        ∀ᶠ x : (S i).Levi F.Carrier in nhds m, Ξ i x = Ξ i m) →
    IsTwistedCharacterFunction πprod (FiniteTensor.isAdmissible_external _ hρ) A₀
      (fun x => ∏ i, Θ i (x i)) ∧
    IsTwistedCharacterFunction ρJ hRef AJ (fun m => ∏ i, Ξ i (m i)) ∧
    ∀ g : SchwartzBruhat (BlockShape.Levi B F.Carrier),
      let U := compactJacquetProductSaturation (F := F.Carrier) B S
      let W := compactJacquetProductChamber (F := F.Carrier) B S
      let L (x : BlockShape.Levi B F.Carrier) := g x * ∏ i, Θ i (x i)
      let Q (m : ∀ i : Fin k, (S i).Levi F.Carrier) :=
        kappaRefinedConstantTerm F.Carrier B S κ g m * ∏ i, Ξ i (m i)
      (∫ x in U, L x ∂orbitalDescentLeviHaar F.Carrier B) =
        ∫ m in W, Q m ∂Measure.pi ν

set_option maxHeartbeats 1400000 in
theorem compactJacquetExternalChamber :
    CompactJacquetExternalChamberStatement F r hr S κ R A hA := by
  classical
  intro hκ hρ hJ hRef Θ Ξ hΘ hΞ hlocΘ hlocΞ
  let μ (i : Fin k) := sphericalHaar F (r i)
  let hτ := FiniteTensor.isAdmissible_external ρᵢJ hJ
  have hΞprod := isTwistedCharacterFunction_external ρᵢJ hJ AᵢJ Ξ hΞ
  obtain ⟨e, he⟩ := kappaRefinedJacquetTensor B S κ R A hA T
  refine ⟨isTwistedCharacterFunction_external (fun i => Rep.ρ (R i)) hρ A Θ hΘ, ?_, ?_⟩
  · let _ : MeasurableSpace (∀ i : Fin k, (S i).Levi F.Carrier) := borel _
    have _ : BorelSpace (∀ i : Fin k, (S i).Levi F.Carrier) := ⟨rfl⟩
    intro η _
    refine ⟨(hΞprod η).1, fun f => ?_⟩
    rw [← twistedDistribution_eq_of_equivalent η hRef hτ e AJ, he]
    exact (hΞprod η).2 f
  · have hBlock (i : Fin k) (f : SchwartzBruhat (GeneralLinear (r i + 1) F.Carrier)) :
        let fJ := kappaParabolicConstantTerm F.Carrier (S i) κ hκ f
        let L (x : GeneralLinear (r i + 1) F.Carrier) := f x * Θ i x
        let Q (m : (S i).Levi F.Carrier) := fJ m * Ξ i m
        let U := compactJacquetSlopeSaturation (F := F.Carrier) (S i)
        let W := compactJacquetRegularLeviChamber (F := F.Carrier) (S i)
        IntegrableOn L U (μ i) ∧ IntegrableOn Q W (ν i) ∧
          (∫ x in U, L x ∂μ i) = ∫ m in W, Q m ∂ν i := by
      dsimp only
      let fJ := kappaParabolicConstantTerm F.Carrier (S i) κ hκ f
      have hL : Integrable (fun x => f x * Θ i x) (μ i) := by
        simpa only [smul_eq_mul] using
          ((hΘ i).apply_haar (μ i)).1.integrable_smul_left_of_hasCompactSupport
            (𝕜 := ℂ) f.continuous f.hasCompactSupport
      have hQ : Integrable (fun m => fJ m * Ξ i m) (ν i) := by
        simpa only [smul_eq_mul] using
          ((hΞ i).apply_haar (ν i)).1.integrable_smul_left_of_hasCompactSupport
            (𝕜 := ℂ) fJ.continuous fJ.hasCompactSupport
      exact ⟨hL.integrableOn, hQ.integrableOn,
        compactJacquetChamberIntegral_of_characterFunctions F (R i).ρ κ hκ (hρ i) (A i)
          (hA i) (S i) (hJ i) (Θ i) (Ξ i) (hΘ i) (hΞ i) (hlocΘ i) (hlocΞ i) f⟩
    intro g
    dsimp only
    rw [orbitalDescentLeviHaar_eq_pi_sphericalHaar F hr]
    exact (compactJacquetProductChamberIntegrals B S κ hκ μ ν Θ Ξ hBlock g).2.2

end Langlands.BaseChange
