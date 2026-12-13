import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussComplexSections
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetOpenCellBridge
import Langlands.Global.Factors.HeckeLocalData
import Langlands.LocalFactor.ArchimedeanCharacterExistence
import Langlands.Group.GL.PositiveIntertwiningIntegral

/-! # The rank-two Gauss phase and the open-cell integral -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData

open KTheory _root_.MeasureTheory Langlands.Global Langlands.Global.HeckeFunctionalEquation
open Langlands.HarmonicAnalysis (UnitaryAdditiveCharacter AdditiveHaarMeasure)
open Langlands.LocalFactor.Archimedean (complexScaledCharacter exists_complexScaledCharacter)
open Langlands.GeneralLinear (transvectionUnit upperUnipotent UpperEntryPair upperEntryCoordinates
  upperEntryCoordinates_apply upperEntryProductMeasure)
open Langlands.Global.RankinSelbergGlobal
open ComplexGodementJacquetComparison (openCellIntegral)
open ComplexJacquetUnipotentMeasure (entryHaar)
open scoped Classical

universe u

local notation "G" => Langlands.GeneralLinear 2 ℂ
local notation "U" => upperUnipotent 2 ℂ
local notation "u₀" => transvectionUnit (0 : Fin 2) 1 (by decide)

private local instance : MeasurableSpace U := borel _
private local instance : BorelSpace U := ⟨rfl⟩

private instance : Unique (UpperEntryPair 2) where
  default := ⟨(0, 1), by decide⟩
  uniq p := by
    rcases p with ⟨⟨i, j⟩, hij⟩
    change i < j at hij
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by revert hij j i; decide
    rfl

private theorem gauss_entry_coordinates (x : ℂ) :
    ((upperEntryCoordinates (K := ℂ) 2).symm (fun _ => x)).val = u₀ x := by
  let u : U := ⟨u₀ x, GeneralLinear.PositiveSpherical.transvectionUnit_mem_upperUnipotent
    (by decide : (0 : Fin 2) < 1) x⟩
  have he : upperEntryCoordinates 2 u = fun _ => x := by
    funext p
    rw [Subsingleton.elim p default, upperEntryCoordinates_apply]
    change Matrix.transvection (0 : Fin 2) 1 x 0 1 = x
    simp [Matrix.transvection]
  rw [← he, Homeomorph.symm_apply_apply]

/-- The entry Haar integral on the upper unipotent of rank two is the scalar Gauss
integral when the phase is the scaled complex character. -/
theorem gaussJacquetIntegral_eq_openCellIntegral (μ : AdditiveHaarMeasure ℂ)
    (a : ℂˣ) (f : G → ℂ) :
    kpRankTwoGaussComplexJacquetIntegral μ.measure (complexScaledCharacter a).complex f =
      openCellIntegral a (entryHaar μ 2) f 1 := by
  let e := (upperEntryCoordinates (K := ℂ) 2).symm.toMeasurableEquiv
  have he : MeasurePreserving e (upperEntryProductMeasure μ 2) (entryHaar μ 2) :=
    ⟨e.measurable, rfl⟩
  have h := measurePreserving_funUnique μ.measure (UpperEntryPair 2)
  unfold openCellIntegral kpRankTwoGaussComplexJacquetIntegral
  rw [← he.integral_comp e.measurableEmbedding, ← h.integral_comp
    (MeasurableEquiv.funUnique (UpperEntryPair 2) ℂ).measurableEmbedding]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  have hz : (e z).val = u₀ (z default) := by
    have hz' : z = fun _ => z default := funext fun p => congrArg z (Subsingleton.elim p default)
    exact (congrArg (fun y => (e y).val) hz').trans (gauss_entry_coordinates _)
  dsimp only
  rw [hz, mul_one, mul_comm]
  congr 1
  unfold complexWhittakerCharacter
  rw [Fin.sum_univ_one]
  change _ = (complexScaledCharacter a).complex (Matrix.transvection (0 : Fin 2) 1 (z default) 0 1)
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.single_apply_same, zero_add]
  rfl

variable {K : Type u} [Field K] [NumberField K]

private theorem gaussAdeleSingle_infinite (p : NumberField.InfinitePlace K) (x : placeCompletion K (.inr p)) :
    kpAdeleSingle (.inr p) x = infiniteAdditiveInclusion K p x := by
  apply Prod.ext
  · funext q
    change RestrictedProduct.single (kpNumberFieldIntegralRings (K := K)) (.inr p) x (.inr q) =
      Pi.single (M := fun v : NumberField.InfinitePlace K => InfiniteCompletion K v) p x q
    by_cases h : q = p
    · subst q
      rw [RestrictedProduct.single_eq_same]
      exact (Pi.single_eq_same (M := fun v : NumberField.InfinitePlace K => InfiniteCompletion K v) p x).symm
    · rw [RestrictedProduct.single_eq_of_ne _ _ (Sum.inr_injective.ne h)]
      exact (Pi.single_eq_of_ne (M := fun v : NumberField.InfinitePlace K => InfiniteCompletion K v) h x).symm
  · apply IsDedekindDomain.FiniteAdeleRing.ext K
    intro v
    change finitePlaceCompletionRingEquiv v
      (RestrictedProduct.single (kpNumberFieldIntegralRings (K := K)) (.inr p) x (.inl v)) = 0
    rw [RestrictedProduct.single_eq_of_ne _ _ (by simp)]
    exact (finitePlaceCompletionRingEquiv v).map_zero

variable [NumberField.IsTotallyComplex K] {S : Finset (FinitePlace K)}
  {ψ : AddChar (Adeles K) Circle}
local notation "ec[" p "]" => NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
  (NumberField.IsTotallyComplex.isComplex p)

/-- The negative character of a scaled root coordinate at a complex place. -/
def gaussPhaseCharacter (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (p : NumberField.InfinitePlace K) (a : ℂˣ) : UnitaryAdditiveCharacter ℂ := by
  have hne : ψ ≠ 1 := by
    obtain ⟨x, hx⟩ := hψ.2.2.1
    exact fun h => hx (DFunLike.congr_fun h x)
  let ψ₀ : UnitaryAdditiveCharacter (Adeles K) := ⟨ψ, hψ.1, hne⟩
  let χ := globalInfiniteAdditiveComponent ψ₀ hψ.2.1 p
  let t : ℂ →+ p.Completion := -(ec[p].symm.toAddMonoidHom.comp (AddMonoidHom.mulLeft (a : ℂ)))
  refine ⟨χ.toAddChar.compAddMonoidHom t, χ.continuous_toFun.comp ?_, ?_⟩
  · have hc : Continuous ec[p].symm :=
      (NumberField.InfinitePlace.Completion.isometryEquivComplexOfIsComplex
        (NumberField.IsTotallyComplex.isComplex p)).symm.continuous
    exact (hc.comp (continuous_const.mul continuous_id)).neg
  · intro h
    apply χ.nontrivial
    apply DFunLike.ext
    intro x
    have he : t ((a : ℂ)⁻¹ * ec[p] (-x)) = x := by
      change -ec[p].symm ((a : ℂ) * ((a : ℂ)⁻¹ * ec[p] (-x))) = x
      rw [mul_inv_cancel_left₀ a.ne_zero, RingEquiv.symm_apply_apply, neg_neg]
    rw [← he]
    exact DFunLike.congr_fun h ((a : ℂ)⁻¹ * ec[p] (-x))

/-- The actual adelic phase agrees with a scaled standard complex character, with the
negative sign and the rational multiplier both absorbed into the scale. -/
theorem exists_gaussAdelicComplexPhase_eq (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (p : NumberField.InfinitePlace K) (a : ℂˣ) :
    ∃ b : ℂˣ, gaussAdelicComplexPhase p ψ a = (complexScaledCharacter b).complex := by
  obtain ⟨b, hb⟩ := exists_complexScaledCharacter (gaussPhaseCharacter hψ p a)
  refine ⟨b, funext fun z => ?_⟩
  exact (congrArg (fun y => (ψ y : ℂ)) (gaussAdeleSingle_infinite p
    (-ec[p].symm ((a : ℂ) * z)))).trans (congrArg (fun x : Circle => (x : ℂ)) (hb z))

end Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData
