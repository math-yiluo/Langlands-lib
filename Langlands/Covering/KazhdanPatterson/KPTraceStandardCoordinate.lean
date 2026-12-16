import Langlands.Covering.KazhdanPatterson.KPTraceLinearFixed
import Langlands.Covering.KazhdanPatterson.KPStandardCosetGeneration
import Langlands.Covering.KazhdanPatterson.CoverRingEquivTransport
import Langlands.Representation.Conductor.SphericalCyclicity.Parahoric

/-! # Standard compact tests under the finite completion comparison -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson
open GeneralLinear.Iwasawa Global Automorphic CompletionPadic Correspondence Unramified
open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity ClassFieldTheory.Global.Artin
open Hecke.HeckeAlgebra.Corner Conductor.SphericalCyclicity
open KPSphericalCuspidalFamily
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

private theorem val_uniformizer_map {A E : Type} [Field A] [Field E] [ValuativeRel A] [ValuativeRel E]
    (e : A ≃+* E) (he : ∀ x, x ∈ FML.ringOfIntegers A ↔ e x ∈ FML.ringOfIntegers E)
    {a : Aˣ} {b : Eˣ} (ha : IsUniformizingElement (ValuativeRel.valuation A) a)
    (hb : IsUniformizingElement (ValuativeRel.valuation E) b) :
    ValuativeRel.valuation E (e a) = ValuativeRel.valuation E (b : E) := by
  let v := ValuativeRel.valuation A
  let w := ValuativeRel.valuation E
  have h : v.IsEquiv (w.comap e.toRingHom) := Valuation.isEquiv_of_val_le_one he
  apply le_antisymm
  · exact (val_lt_one_iff_le_uniformizer hb _).1 (h.lt_one_iff_lt_one.mp ha.1)
  · have ht : v (e.symm b) < 1 := h.lt_one_iff_lt_one.mpr (by
      change w (e (e.symm b)) < 1
      rw [e.apply_symm_apply]
      exact hb.1)
    have hm : w (e (e.symm b)) ≤ w (e a) := (h _ _).mp ((val_lt_one_iff_le_uniformizer ha _).1 ht)
    rwa [e.apply_symm_apply] at hm

variable {K : Type} [Field K] [NumberField K] (v : Global.FinitePlace K) {r : ℕ}
local notation "F" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "E" => padicField v
local notation "I" => GeneralLinearGroup.integralSubgroup (Fin (r+1)) (FML.ringOfIntegers F)
local notation "U" => sphericalOpenSubgroup E r
local notation "X" => FiniteLocalGL K (r+1) v
local notation "G" => GeneralLinear (r+1) F

/-- Identify the matrix group of the ordinary Hecke operators with the one
used in the orbital integrals at a finite place. -/
def kpTraceStandardCoordinate (r : ℕ) : FiniteLocalGL K (r+1) v ≃* GeneralLinear (r+1) F :=
  generalLinearRingEquiv (adicComparison v).symm

local notation "e" => kpTraceStandardCoordinate v r

private theorem mem_integer_iff (x : FiniteCompletion K v) :
    (adicComparison v).symm x ∈ FML.ringOfIntegers F ↔ x ∈ v.adicCompletionIntegers K := by
  change (adicComparison v).symm x ∈ (ValuativeRel.valuation F).integer ↔ _
  rw [← kpNumberFieldIntegralRings_finite_eq v]
  refine (mem_kpNumberFieldIntegralRings_iff_norm v ((adicComparison v).symm x)).trans ?_
  rw [← adicComparison_mem_integers_iff, RingEquiv.apply_symm_apply]

theorem kpTraceStandardCoordinate.level (x : X) : (e) x ∈ I ↔ x ∈ U := by
  change (e) x ∈ I ↔ x ∈ sphericalSubgroup E r
  rw [← FiniteAdelicGL.localIntegral_eq_sphericalSubgroup K v r, GeneralLinearGroup.mem_integralSubgroup]
  change _ ↔ x ∈ FiniteAdelicGL.localIntegral K (r+1) v
  rw [FiniteAdelicGL.mem_localIntegral]
  simp only [kpTraceStandardCoordinate, generalLinearRingEquiv_apply, ← map_inv, mem_integer_iff]

theorem kpTraceStandardCoordinate.valuation {ϖ : (F)ˣ}
    (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ) :
    ValuativeRel.valuation F ((adicComparison v).symm ((E).canonicalTopologicalData.uniformizerUnit : FiniteCompletion K v)) =
      ValuativeRel.valuation F (ϖ : F) := by
  let : ValuativeRel (FiniteCompletion K v) := (E).canonicalTopologicalData.valuativeRel
  apply val_uniformizer_map (adicComparison v).symm _ (uniformizerUnit_isUniformizingElement E) hϖ
  exact fun x => ((FiniteAdelicGL.mem_localIntegers_iff_canonical K v x).symm.trans
    (mem_integer_iff v x).symm)

/-- The representative attached to a given uniformizer in the orbital coordinates. -/
def kpTraceStandardRepresentative (r : ℕ) (ϖ : (F)ˣ) (i : Fin (r+2)) : FiniteLocalGL K (r+1) v :=
  (kpTraceStandardCoordinate v r).symm (diagonalUnits (kpStandardTuple r ϖ i))

attribute [local instance] CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace

private local instance (r : ℕ) : T2Space (FiniteLocalGL K (r+1) v) :=
  (E).canonicalTopologicalData.generalLinearT2Space (r+1)
private local instance (r : ℕ) : (sphericalHaar E r).IsHaarMeasure := sphericalHaar_isHaar E r

theorem kpTraceStandardCoordinate.standard {ϖ : (F)ˣ}
    (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ) (i : Fin (r+2)) :
    standardHeckeElement E r i = doubleCoset U (sphericalOpenSubgroup_isCompact E r)
      (sphericalHaar E r) (kpTraceStandardRepresentative v r ϖ i) := by
  let b := (E).canonicalTopologicalData.uniformizerUnit
  let a := Units.map (adicComparison v).symm.toMonoidHom b
  let x := kpTraceStandardRepresentative v r ϖ i
  let y := standardDiagonal E r i
  have hx : (e) x = diagonalUnits (kpStandardTuple r ϖ i) := (e).apply_symm_apply _
  have hy : (e) y = diagonalUnits (kpStandardTuple r a i) := by
    change generalLinearRingEquiv (adicComparison v).symm (diagonalUnits (kpStandardTuple r b i)) = _
    rw [generalLinearRingEquiv_diagonalUnits]
    congr 1
    funext j
    simp only [kpStandardTuple, apply_ite (Units.map _), map_one, a]
  have hk : x⁻¹ * y ∈ U := by
    rw [← kpTraceStandardCoordinate.level v, map_mul, map_inv, hx, hy, ← map_inv, ← map_mul,
      diagonalUnits_mem_integralSubgroup_iff]
    intro j
    simp only [Pi.mul_apply, Pi.inv_apply, kpStandardTuple]
    split
    · rw [Valuation.mem_unitGroup_iff F (ValuativeRel.valuation F), Units.val_mul,
        Units.val_inv_eq_inv_val, map_mul, map_inv₀]
      have ha : ValuativeRel.valuation F (a : F) = ValuativeRel.valuation F (ϖ : F) :=
        kpTraceStandardCoordinate.valuation v hϖ
      rw [ha, inv_mul_cancel₀ (valuation_pos (ValuativeRel.valuation F) ϖ).ne']
    · simp
  apply doubleCoset_eq_of_mem
  exact (Hecke.TestFunction.mem_doubleCosetSet U x y).mpr
    ⟨1, (U).one_mem, _, hk, by rw [one_mul, mul_inv_cancel_left]⟩

end Langlands.KazhdanPatterson
