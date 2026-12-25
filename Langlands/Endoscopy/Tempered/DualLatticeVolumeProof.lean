import Langlands.Endoscopy.Tempered.DualLatticeVolumeStatement
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalMinimalModulusDeterminant

/-! # Fourier inversion and the volume of a right annihilator -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory Module HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open LinearMap (BilinForm)

namespace DualLatticeVolume

/-- Fourier inversion at zero for the indicator of a compact open subgroup. -/
theorem fourierConstant {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [CompactOpenExhaustion X] [MeasurableSpace X] [BorelSpace X]
    {e : X → X → ℂ} (he : IsSelfDualBicharacter e) (μ : Measure X) [μ.IsAddHaarMeasure]
    {L : AddSubgroup X} (hLo : IsOpen (L : Set X)) (hLc : IsCompact (L : Set X)) :
    bicharacterFourierConstant μ e = μ.real (L : Set X) *
      μ.real (he.annihilator (L : Set X) : Set X) := by
  have hAo := he.isOpen_annihilator hLc
  have hinv := bicharacterFourier_bicharacterFourier_eq he μ
    (indicator_one_mem_schwartzBruhatSubmodule L hLc hLo) 0
  have hφ : bicharacterFourier μ e ((L : Set X).indicator fun _ => (1 : ℂ)) =
      fun y => (μ.real (L : Set X) : ℂ) *
        (he.annihilator (L : Set X) : Set X).indicator (fun _ => (1 : ℂ)) y := by
    funext y
    rw [BicharacterFourier.Internal.bicharacterFourier_indicator μ he L hLo y]
    by_cases hy : y ∈ (he.annihilator (L : Set X) : Set X)
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, mul_one]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
  rw [hφ, bicharacterFourier_const_mul,
    BicharacterFourier.Internal.bicharacterFourier_indicator μ he _ hAo 0,
    Set.indicator_of_mem (he.annihilator _).zero_mem, neg_zero,
    Set.indicator_of_mem L.zero_mem, mul_one] at hinv
  exact_mod_cast hinv.symm

end DualLatticeVolume

theorem dualLatticeVolume : DualLatticeVolumeStatement := by
  intro F _ _ _ _ Y _ _ _ _ _ _ _ ψ μ _ β α I _ _ b D L hs hn hD hdet hLo hLc
  let : IsFiniteDimensionalOverLocalField F Y := ⟨inferInstance, inferInstance⟩
  let := IsModuleTopology.isTopologicalAddGroup F Y
  have he := isSelfDualBicharacter_pairingCharacter ψ hs hn
  have hβ : (β.toMatrix b).det ≠ 0 := (BilinForm.nondegenerate_iff_det_ne_zero b).mp hn
  have hα : α.Nondegenerate := (BilinForm.nondegenerate_iff_det_ne_zero b).mpr
    (hdet.symm ▸ mul_ne_zero hD hβ)
  let T := (α.flip.toDual hα.flip).trans (β.toDual hn).symm
  have hT (z y : Y) : β z (T y) = α z y := by
    rw [hs.eq z]
    change β ((β.toDual hn).symm (α.flip.toDual hα.flip y)) z = α z y
    exact BilinForm.apply_toDual_symm_apply _ _
  have hcomp : β.compRight T.toLinearMap = α := by
    ext z y
    exact hT z y
  have hdetT : (LinearEquiv.det T : F) = D := by
    have hm := congrArg (fun P : BilinForm F Y => (P.toMatrix b).det) hcomp
    change ((β.compRight T.toLinearMap).toMatrix b).det = (α.toMatrix b).det at hm
    rw [BilinForm.toMatrix_compRight, Matrix.det_mul, LinearMap.det_toMatrix, hdet,
      mul_comm D] at hm
    rw [LinearEquiv.coe_det]
    exact mul_left_cancel₀ hβ hm
  let A := he.annihilator (L : Set Y)
  have hA : {y | ∀ z ∈ L, ψ.complex (α z y) = 1} = T ⁻¹' (A : Set Y) := by
    ext y
    change (∀ z ∈ L, ψ.complex (α z y) = 1) ↔ T y ∈ he.annihilator (L : Set Y)
    rw [he.mem_annihilator]
    change _ ↔ ∀ z ∈ L, ψ.complex (β z (T y)) = 1
    simp only [hT]
  have hmeas : Measurable (T : Y → Y) := (linearEquivToContinuousAddEquiv T).continuous.measurable
  have hmap : μ.real (T ⁻¹' (A : Set Y)) = (μ.map T).real (A : Set Y) := by
    rw [measureReal_def, measureReal_def, Measure.map_apply hmeas
      (he.isOpen_annihilator hLc).measurableSet]
  rw [DualLatticeVolume.fourierConstant he μ hLo hLc, hA, hmap, map_linearEquiv_addHaar,
    measureReal_nnreal_smul_apply, NNReal.coe_inv,
    HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue, hdetT]
  have hnD := (LocalField.residueNormalizedAbsoluteValue F).ne_zero hD
  field_simp
  rfl

end Langlands.Endoscopy.Tempered
