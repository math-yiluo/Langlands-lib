import Langlands.Endoscopy.Tempered.ExponentialModulusStatement
import Langlands.Endoscopy.Tempered.ExponentialHaarProof
import Langlands.Global.LocalModularCharacter.ComparisonMeasure
import Langlands.HarmonicAnalysis.Bicharacter.SelfDual

/-! # Computing the modular character by comparing two compact open sets -/

noncomputable section
open scoped Topology ENNReal NNReal
namespace Langlands.Endoscopy.Tempered
open MeasureTheory MeasureTheory.Measure Filter NormedSpace HarmonicAnalysis

universe f g y v

/-- Pushing forward by the inverse multiplies Haar measure by the absolute
value of the forward determinant. -/
theorem map_inverse_linear {F Y : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure Y) [ν.IsAddHaarMeasure] (T : Y ≃ₗ[F] Y) :
    ν.map T.symm = distribHaarChar F (LinearEquiv.det T) • ν := by
  rw [map_linearEquiv_addHaar, LinearEquiv.det_symm, map_inv, map_inv, inv_inv]

private theorem image_volume {F Y : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure Y) [ν.IsAddHaarMeasure] (T : Y ≃ₗ[F] Y) (U : Set Y) (ho : IsOpen U) :
    ν.real (T '' U) = (distribHaarChar F (LinearEquiv.det T) : ℝ) * ν.real U := by
  let _ := IsModuleTopology.isTopologicalAddGroup F Y
  have hm : Measurable T.symm :=
    (IsModuleTopology.continuous_of_linearMap T.symm.toLinearMap).measurable
  have h : ν (T '' U) = ν.map T.symm U := by
    rw [Measure.map_apply hm ho.measurableSet, T.image_eq_preimage_symm]
  rw [map_inverse_linear, Measure.smul_apply] at h
  simp [measureReal_def, h, ENNReal.smul_def]

private theorem conj_exp {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
    [CharZero F] [CompleteSpace F] {A : Type*} [NormedRing A] [NormedAlgebra F A]
    [FiniteDimensional F A] {G : Type*} [Group G] (ρ : G →* A) (g : G) (x : A) :
    exp (ρ g * x * ρ g⁻¹) = ρ g * exp x * ρ g⁻¹ := by
  let u : Aˣ := ⟨ρ g, ρ g⁻¹, by rw [← map_mul, mul_inv_cancel, map_one],
    by rw [← map_mul, inv_mul_cancel, map_one]⟩
  let a : A ≃ₐ[F] A := MulSemiringAction.toAlgEquiv F A (ConjAct.toConjAct u)
  have h := UnitConjugation.map_exp_sub_one a x
  rw [map_sub, map_one, sub_left_inj] at h
  exact h.symm

set_option maxHeartbeats 800000 in
/-- Evaluate the volume ratio under conjugation inside a single chart. -/
theorem exponentialModulus : ExponentialModulusStatement.{f,g,y,v} := by
  intro F _ _ _ _ _ _ A _ _ _ G _ _ _ _ _ _ Y _ _ _ _ i ρ e hi hρ he he₀ hrep g T hT
  borelize G Y
  let _ := locallyCompactSpace_of_finiteDimensional F Y
  let _ := FiniteDimensional.complete F A
  let _ := FiniteDimensional.complete F Y
  let _ := compactOpenExhaustion_of_finiteDimensional F Y
  let μ : Measure G := haar
  let ν : Measure Y := addHaar
  obtain ⟨L,hc,ho,_⟩ := CompactOpenExhaustion.exists_superset (∅ : Set Y) isCompact_empty
  obtain ⟨c,_,V,hv,hV,hvol⟩ := exponentialLeftHaar μ ν i ρ e L hi he he₀ hrep ho hc
  have ht : Continuous T := IsModuleTopology.continuous_of_linearMap T.toLinearMap
  have hv' : T ⁻¹' V ∈ 𝓝 (0 : Y) := ht.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  obtain ⟨U,huc,huo,hu⟩ := CompactOpenExhaustion.exists_subset _ (inter_mem hv hv')
  have hU := hu.trans Set.inter_subset_left
  have hW : T '' (U : Set Y) ⊆ V := Set.image_subset_iff.mpr (hu.trans Set.inter_subset_right)
  have hwo : IsOpen (T '' (U : Set Y)) := by
    rw [T.image_eq_preimage_symm]
    exact huo.preimage (IsModuleTopology.continuous_of_linearMap T.symm.toLinearMap)
  have hconj : e '' (T '' (U : Set Y)) = (fun z => g * z * g⁻¹) '' (e '' (U : Set Y)) := by
    rw [Set.image_image, Set.image_image]
    apply Set.image_congr
    intro x hx
    apply hρ
    rw [hrep _ (hV (hW ⟨x,hx,rfl⟩)), hT, conj_exp (F := F), map_mul, map_mul,
      hrep _ (hV (hU hx))]
  have hpos : 0 < ν.real (U : Set Y) := ENNReal.toReal_pos
    (huo.measure_pos ν ⟨0, U.zero_mem⟩).ne' huc.measure_ne_top
  have hscale (S : Set G) : (c • μ).real ((fun z => g * z * g⁻¹) '' S) =
      (modularCharacter g : ℝ) * (c • μ).real S := by
    simp only [measureReal_def, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
      Global.LocalModularCharacter.measure_conj_image μ g S, ENNReal.toReal_mul,
      ENNReal.coe_toReal, mul_left_comm]
  apply NNReal.eq
  apply mul_right_cancel₀ hpos.ne'
  rw [← image_volume ν T _ huo, ← hvol _ hW hwo (huc.image ht), hconj, hscale,
    hvol _ hU huo huc]

end Langlands.Endoscopy.Tempered
