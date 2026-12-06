import Langlands.Analysis.Local.ProductHaarNormalization
import Langlands.Global.AdelicGroupPolish
import Langlands.Shimura.PEL.HarrisKottwitzGeometricSide
import Langlands.Shimura.PEL.HarrisKottwitzHaarScaling
import Langlands.Shimura.Unitary.HarrisNormOneCompactQuotient
import Langlands.Shimura.Unitary.SimilitudeAdelicGroupPoints

/-! # The finite Haar factor of the Harris quotient -/

noncomputable section

set_option autoImplicit false

open MeasureTheory NumberField Set Topology
open Langlands.Global Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.CentralSimpleUnitaryData

open KottwitzGlobal KottwitzReal

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

set_option hygiene false in
local notation "σ" => D.rationalInvolution
set_option hygiene false in
local notation "G₁" => normOne D.rationalInvolution
set_option hygiene false in
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
set_option hygiene false in
local notation "H" => QuotientPoints D.rationalInvolution

private local instance : MeasurableSpace Gf := borel Gf
private local instance : BorelSpace Gf := ⟨rfl⟩

set_option maxHeartbeats 600000 in
/-- The given quotient Haar measure is the product of the given real Haar measure
and a right-invariant finite adelic Haar measure giving the level volume one. -/
theorem exists_kottwitzFiniteHaar (J : Subgroup Gf) (hJ : IsOpen (J : Set Gf))
    {μ₁ : Measure G₁} [μ₁.IsHaarMeasure] {μH : Measure H}
    (hμ : IsProductHaar σ μ₁ J μH) :
    ∃ μf : Measure Gf, μf.IsHaarMeasure ∧ μf.Regular ∧ μf.IsMulRightInvariant ∧
      μf (J : Set Gf) = 1 ∧
      @MeasurePreserving (G₁ × Gf) H _ (KottwitzGlobal.instMeasurableSpaceQuotientPoints σ)
        (fun p => p) (μ₁.prod μf) μH := by
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let ef := D.finiteAdelicPointsContinuousEquiv.toHomeomorph
  let : SecondCountableTopology Gf := ef.symm.secondCountableTopology
  let e : G₁ × Gf ≃ₜ* H := ⟨MulEquiv.refl _, continuous_id, continuous_id⟩
  obtain ⟨μf, hHaar, hRegular, hRight, hMap⟩ :=
    productHaarNormalization e μ₁ μH inferInstance hμ.isHaarMeasure hμ.isMulRightInvariant
  let := hHaar
  have he : Measurable e := e.continuous.measurable
  refine ⟨μf, hHaar, hRegular, hRight, ?_, ⟨he, hMap⟩⟩
  obtain ⟨B, hBc, hBn⟩ := exists_compact_mem_nhds (1 : G₁)
  have hB := hBc.measurableSet
  have hRect : @MeasurableSet H _ (B ×ˢ (J : Set Gf)) :=
    (hB.preimage (show Continuous (fun x : H => x.1) from continuous_fst).measurable).inter
      (hJ.measurableSet.preimage
        (show Continuous (fun x : H => x.2) from continuous_snd).measurable)
  have hvol : μ₁ B * μf (J : Set Gf) = μ₁ B := by
    calc
      μ₁ B * μf (J : Set Gf) = (μ₁.prod μf) (B ×ˢ (J : Set Gf)) :=
        (Measure.prod_prod B (J : Set Gf)).symm
      _ = μH (B ×ˢ (J : Set Gf)) := by
        rw [← hMap, Measure.map_apply he hRect]
        rfl
      _ = μ₁ B := hμ.rectangle B hB
  have hBtop : μ₁ B ≠ ⊤ := hBc.measure_lt_top.ne
  apply (ENNReal.mul_left_inj (Measure.measure_pos_of_mem_nhds μ₁ hBn).ne' hBtop).mp
  simpa only [mul_comm _ (μ₁ B), mul_one] using hvol

/-- A finite Haar factor of the prescribed quotient measure, with the
level subgroup of volume one and the specified real Haar factor. -/
noncomputable def kottwitzFiniteHaar (J : Subgroup Gf) (hJ : IsOpen (J : Set Gf))
    {μ₁ : Measure G₁} [μ₁.IsHaarMeasure] {μH : Measure H}
    (hμ : IsProductHaar σ μ₁ J μH) :
    { μf : Measure Gf // μf.IsHaarMeasure ∧ μf.Regular ∧ μf.IsMulRightInvariant ∧
      μf (J : Set Gf) = 1 ∧
      @MeasurePreserving (G₁ × Gf) H _ (KottwitzGlobal.instMeasurableSpaceQuotientPoints σ)
        (fun p => p) (μ₁.prod μf) μH } :=
  Classical.indefiniteDescription _ (D.exists_kottwitzFiniteHaar J hJ hμ)

end Langlands.Shimura.CentralSimpleUnitaryData
