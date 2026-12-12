import Langlands.Covering.KazhdanPatterson.DegreeWindowHaar
import Langlands.Covering.KazhdanPatterson.KPCentralUnitarization
import Langlands.Covering.KazhdanPatterson.LocalSplitSecondCountable
import Langlands.Weil.Representation.ContinuityProof

/-! # The common determinant window on a finite central cover and its subgroups -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory Set BaseChange QuotientIntegration _root_.Topology
open NormalizedTwoCocycle.Extension (projection)
open scoped ENNReal

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))

local notation "E" => σ.Extension
local notation "Z" => Subgroup.center E
local notation "Q" => E ⧸ Z

/-- The window of width `r * n`, the degree of the central power of a scalar uniformizer. -/
def kpDeterminantWindow : Set E := degreeWindow (kpDeterminantOrder σ) (r * n) 0

theorem continuous_kpDeterminantOrder_toAdd :
    letI := D.topology
    Continuous fun x => (kpDeterminantOrder σ x).toAdd := by
  let := D.topology
  let T := LocalFieldData.ofInstances F
  have h : IsOpen (T.ordUnits.ker : Set Fˣ) := by
    rw [T.ker_ordUnits]
    exact T.isOpen_ker_normalizedAbsUnits
  exact continuous_toAdd.comp ((Weil.continuous_of_open_kernel T.ordUnits h).comp
    (GeneralLinear.determinantContinuous.continuous.comp D.continuous_projection))

theorem isClopen_kpDeterminantWindow :
    letI := D.topology
    IsClopen (kpDeterminantWindow σ) := by
  let := D.topology
  exact (isClopen_discrete (Ico (0 : ℤ) (0 + ((r * n : ℕ) : ℤ)))).preimage
    (continuous_kpDeterminantOrder_toAdd σ D)

theorem kpDeterminantWindow_conj_iff (x g : E) :
    x⁻¹ * g * x ∈ kpDeterminantWindow σ ↔ g ∈ kpDeterminantWindow σ := by
  simp [kpDeterminantWindow, degreeWindow, add_comm]

/-- Haar measure on the actual central quotient obtained by the common window. -/
theorem isHaarMeasure_map_kpDeterminantWindow (hr : 0 < r) (hn : (n : F) ≠ 0) :
    letI := D.topology
    ∀ [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Q] [BorelSpace Q]
      (μ : Measure E) [μ.IsHaarMeasure],
      ((μ.restrict (kpDeterminantWindow σ)).map (QuotientGroup.mk : E → Q)).IsHaarMeasure := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have hZ : IsClosed (Z : Set E) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  intro _ _ _ _ μ _
  have hn' : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simp))
  obtain ⟨z, hz⟩ := exists_kpCentralDeterminantOrder_uniformizer σ
  exact degreeWindowQuotientMeasure_isHaarMeasure (kpDeterminantOrder σ) Z μ
    (continuous_kpDeterminantOrder_toAdd σ D) (Nat.mul_pos hr hn') (z := z) hz
    (isCompact_kpCentralDeterminantOrder_ker σ D hr hn)

variable (J : Subgroup σ.Extension)
local notation "ZJ" => Subgroup.subgroupOf Z J
local notation "QJ" => J ⧸ ZJ

/-- Restricting the degree to any closed subgroup containing the center yields the same
window construction for its quotient by the ambient center. -/
theorem isHaarMeasure_map_subgroup_kpDeterminantWindow (hr : 0 < r) (hn : (n : F) ≠ 0)
    (hle : Z ≤ J) :
    letI := D.topology
    IsClosed (X := E) (J : Set E) →
    ∀ [MeasurableSpace J] [BorelSpace J] [MeasurableSpace QJ] [BorelSpace QJ]
      (μ : Measure J) [μ.IsHaarMeasure],
      ((μ.restrict {j | j.val ∈ kpDeterminantWindow σ}).map
        (QuotientGroup.mk : J → QJ)).IsHaarMeasure := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have hZ : IsClosed (Z : Set E) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have hZJ : IsClosed (ZJ : Set J) := hZ.preimage continuous_subtype_val
  intro hJ _ _ _ _ μ _
  have := hJ.locallyCompactSpace
  have hn' : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simp))
  obtain ⟨z, hz⟩ := exists_kpCentralDeterminantOrder_uniformizer σ
  let i : Z → ZJ := fun x => ⟨⟨x.val, hle x.property⟩, x.property⟩
  have hi : Continuous i := (continuous_subtype_val.subtype_mk _).subtype_mk _
  refine degreeWindowQuotientMeasure_isHaarMeasure ((kpDeterminantOrder σ).comp J.subtype) ZJ μ
    ((continuous_kpDeterminantOrder_toAdd σ D).comp continuous_subtype_val)
    (Nat.mul_pos hr hn') (z := i z) hz ?_
  convert (isCompact_kpCentralDeterminantOrder_ker σ D hr hn).image hi using 1
  ext x
  constructor
  · intro hx
    exact ⟨⟨x.val.val, x.property⟩, hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact hy

/-- The window integral divided by the subgroup window mass agrees with the normalized
integral for any Haar measure on the compact quotient. -/
theorem normalized_integral_subgroup_kpDeterminantWindow (hr : 0 < r) (hn : (n : F) ≠ 0)
    (hle : Z ≤ J) :
    letI := D.topology
    IsClosed (J : Set E) → CompactSpace QJ →
    ∀ [MeasurableSpace J] [BorelSpace J] [MeasurableSpace QJ] [BorelSpace QJ]
      (μ : Measure J) [μ.IsHaarMeasure] (ν : Measure QJ) [ν.IsHaarMeasure]
      (p : QJ → ℂ), Measurable p →
      (((μ {j | j.val ∈ kpDeterminantWindow σ}).toReal : ℂ)⁻¹ *
        ∫ j in {j : J | j.val ∈ kpDeterminantWindow σ}, p (QuotientGroup.mk j) ∂μ) =
        ((ν univ).toReal : ℂ)⁻¹ * ∫ q, p q ∂ν := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := D.t2Space
  have hZ : IsClosed (Z : Set E) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have hZJ : IsClosed (ZJ : Set J) := hZ.preimage continuous_subtype_val
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  have := localSplit_secondCountableTopology σ D
  have : SecondCountableTopology J := TopologicalSpace.Subtype.secondCountableTopology (J : Set E)
  have : SecondCountableTopology QJ :=
    IsOpenQuotientMap.secondCountableTopology QuotientGroup.isOpenQuotientMap_mk
  intro hJ hQ _ _ _ _ μ _ ν _ p hp
  let W := {j : J | j.val ∈ kpDeterminantWindow σ}
  let q : J → QJ := QuotientGroup.mk
  have hq : Measurable q := QuotientGroup.continuous_mk.measurable
  let ρ := (μ.restrict W).map q
  have : ρ.IsHaarMeasure := isHaarMeasure_map_subgroup_kpDeterminantWindow σ D J hr hn hle hJ μ
  have hm : ρ univ = μ W := by
    rw [show ρ = (μ.restrict W).map q from rfl, Measure.map_apply hq MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  have hi : ∫ t, p t ∂ρ = ∫ j in W, p (q j) ∂μ :=
    integral_map hq.aemeasurable hp.aestronglyMeasurable
  rw [← hm, ← hi]
  let a := Measure.haarScalarFactor ρ ν
  have ha : (a : ℝ) ≠ 0 := by exact_mod_cast (Measure.haarScalarFactor_pos_of_isHaarMeasure ρ ν).ne'
  have hρ : ρ = (a : ℝ≥0∞) • ν := Measure.isMulLeftInvariant_eq_smul ρ ν
  rw [hρ, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul, Complex.ofReal_mul]
  have ha' : (↑(a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ ha']

end Langlands.KazhdanPatterson
