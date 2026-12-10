import Langlands.Shimura.Unitary.UnitaryLastRowBasisChart
import Langlands.Shimura.Unitary.UnitaryLastRowHaar

/-!
# Recurrence for the trace volume of the compact unitary group

The last-row fibration compares the infinitesimal Haar mass of a product
box with the mass of its vertical box and horizontal sphere image.
-/

open Filter Matrix MeasureTheory Metric Set
open Langlands.LinearLieGroup
open scoped ENNReal Matrix.Norms.L2Operator Topology

namespace Langlands.Shimura

noncomputable section

set_option autoImplicit false

local notation "M" k:max => Matrix (Fin k) (Fin k) ℂ
local notation "U" k:max => signatureUnitary k k
local notation "K" k:max => Matrix.unitaryGroup (Fin k) ℂ
local notation "V" k:max => skewCommutant (signatureAdjoint k k) (1 : M k)
local notation "dₕ" k:max => Fintype.card (UnitaryLastRowIndex k)
local notation "eK" k:max => definiteSignatureUnitaryEquiv k
local notation "expModel" k:max => isExpLieAlgebra_signatureUnitary k k
local notation "B" k:max => LinearMap.BilinForm.restrict (matrixRealTraceForm k) (V k)

variable {m : ℕ}

private theorem measurableSet_unitaryLastRowBasisChart_image {d : ℕ}
    [MeasurableSpace (K (m + 1))] [BorelSpace (K (m + 1))]
    (b : Module.Basis (Fin d) ℝ (V m)) (ε : ℝ) :
    MeasurableSet (eK (m + 1) '' (unitaryLastRowBasisChart b '' ball 0 ε)) := by
  let D := ball (0 : Fin (d + dₕ m) → ℝ) ε
  let : LocallyCompactSpace D := isOpen_ball.locallyCompactSpace
  have hD : IsSigmaCompact D := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have hf : Continuous (eK (m + 1) ∘ unitaryLastRowBasisChart b) :=
    (eK (m + 1)).continuous.comp (continuous_unitaryLastRowBasisChart b)
  rw [← Set.image_comp]
  obtain ⟨C, hC, hcover⟩ := hD.image hf
  rw [← hcover]
  exact MeasurableSet.iUnion (fun j => (hC j).measurableSet)

private theorem measureReal_map_definite_image {k : ℕ}
    [MeasurableSpace (U k)] [BorelSpace (U k)] [MeasurableSpace (K k)] [BorelSpace (K k)]
    (μ : Measure (U k)) (A : Set (U k)) :
    (μ.map (eK k)).real (eK k '' A) = μ.real A := by
  have hE : MeasurableEmbedding (eK k) := (eK k).toHomeomorph.measurableEmbedding
  rw [measureReal_def, hE.map_apply,
    Set.preimage_image_eq _ (eK k).injective]
  rfl

/-- Increasing the rank of the compact unitary group multiplies its total
trace volume by \((2\pi)^{m+1}/m!\). -/
theorem measureReal_definiteSignature_succ
    [MeasurableSpace (U m)] [BorelSpace (U m)]
    [MeasurableSpace (U (m + 1))] [BorelSpace (U (m + 1))]
    (η : Measure (U m)) [η.IsHaarMeasure] (μ : Measure (U (m + 1))) [μ.IsHaarMeasure]
    (hη : (expModel m).HasExponentialDensity η (B m) 1)
    (hμ : (expModel (m + 1)).HasExponentialDensity μ (B (m + 1)) 1) :
    μ.real univ = η.real univ * ((2 * Real.pi) ^ (m + 1) / (m.factorial : ℝ)) := by
  let j := Module.finrank ℝ (V m)
  let b := Module.finBasis ℝ (V m)
  let v := Real.sqrt |(LinearMap.BilinForm.toMatrix b (B m)).det|
  let ν := harrisBoundarySphereMeasure (m + 1)
  let s := unitaryLastRowHorizontalExp m
  let q := unitaryLastRowSphere (m := m)
  have hηlim : Tendsto (fun ε : ℝ => η.real ((expModel m).exponentialBox b ε) / (2 * ε) ^ j)
      (𝓝[>] 0) (𝓝 v) := by
    simpa only [one_mul] using hη.tendsto_basis (expModel m) b
  have hμlim : Tendsto (normalizedChartBoxMass μ (unitaryLastRowBasisChart b)) (𝓝[>] 0)
      (𝓝 ((2 : ℝ) ^ m * v)) := by
    simpa only [one_mul] using tendsto_unitaryLastRowBasisChartMass μ hμ b
  have hνlim : Tendsto (fun ε : ℝ => ν.real ((q ∘ s) '' ball 0 ε) / (2 * ε) ^ dₕ m)
      (𝓝[>] 0) (𝓝 1) := tendsto_unitaryLastRowHorizontalSphereBoxMass m
  let : MeasurableSpace (K m) := borel _
  let : BorelSpace (K m) := ⟨rfl⟩
  let : MeasurableSpace (K (m + 1)) := borel _
  let : BorelSpace (K (m + 1)) := ⟨rfl⟩
  let ηK := η.map (eK m)
  let μK := μ.map (eK (m + 1))
  let : ηK.IsHaarMeasure := (eK m).isHaarMeasure_map η
  let : μK.IsHaarMeasure := (eK (m + 1)).isHaarMeasure_map μ
  have hηK : ηK.real univ = η.real univ := by
    simpa only [Set.image_univ, Set.range_eq_univ.mpr (eK m).surjective] using
      measureReal_map_definite_image η univ
  have hμK : μK.real univ = μ.real univ := by
    simpa only [Set.image_univ, Set.range_eq_univ.mpr (eK (m + 1)).surjective] using
      measureReal_map_definite_image μ univ
  have hprod : Tendsto
      (fun ε => η.real univ * normalizedChartBoxMass μ (unitaryLastRowBasisChart b) ε)
      (𝓝[>] 0) (𝓝 (v * (μ.real univ / ν.real univ * 1))) := by
    refine (hηlim.mul (tendsto_const_nhds.mul hνlim)).congr' ?_
    filter_upwards [self_mem_nhdsWithin, eventually_unitaryLastRowHorizontalSphereBox m]
      with ε (hε : 0 < ε) ⟨hinj, hC⟩
    let bset := eK m '' (expModel m).exponentialBox b ε
    let aset := eK (m + 1) '' (unitaryLastRowBasisChart b '' ball 0 ε)
    have hbox : aset = Set.image2 (fun a x => unitaryLastRowBlock m a * s x) bset (ball 0 ε) :=
      image_unitaryLastRowBasisChart b hε
    have hA : MeasurableSet aset := measurableSet_unitaryLastRowBasisChart_image b ε
    have hmass := measure_unitaryLastRowImage2 ηK μK s bset (ball 0 ε) hinj hC (hbox ▸ hA)
    rw [← hbox] at hmass
    have hreal := congrArg ENNReal.toReal hmass
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ← measureReal_def, hηK, hμK,
      aset, bset, ηK, μK, measureReal_map_definite_image] at hreal
    rw [normalizedChartBoxMass, ← mul_div_assoc (η.real univ), hreal, pow_add]
    field_simp
    ring
  have hv : 0 < v :=
    Real.sqrt_pos.2 (abs_pos.2 ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp
      (nondegenerate_matrixRealTraceForm_signature m m)))
  have heq := tendsto_nhds_unique hprod (tendsto_const_nhds.mul hμlim)
  have hratio : μ.real univ / ν.real univ = η.real univ * (2 : ℝ) ^ m := by
    apply mul_right_cancel₀ hv.ne'
    simpa only [mul_one, mul_comm v, mul_assoc] using heq
  have hνpos : 0 < ν.real univ := by
    change 0 < (harrisBoundarySphereMeasure (m + 1)).real univ
    rw [measureReal_harrisBoundarySphereMeasure_univ]
    positivity
  rw [div_eq_iff hνpos.ne'] at hratio
  change μ.real univ = η.real univ * (2 : ℝ) ^ m *
    (harrisBoundarySphereMeasure (m + 1)).real univ at hratio
  rw [hratio, measureReal_harrisBoundarySphereMeasure_univ, mul_pow, pow_succ (2 : ℝ) m]
  ring

end

end Langlands.Shimura
