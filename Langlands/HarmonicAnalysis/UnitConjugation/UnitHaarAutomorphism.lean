import Langlands.BaseChange.FiniteAlgebraUnits
import Langlands.Group.GL.LocalFieldTopology
import Langlands.HarmonicAnalysis.Bicharacter.SelfDual
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Langlands.HarmonicAnalysis.UnitConjugation.UnitHaarDensity
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected

/-! # The Haar modulus of a linear action on the units of a local algebra -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal NNReal

variable {F A : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  [TopologicalSpace A] [IsModuleTopology F A]

variable [IsTopologicalRing A] [MeasurableSpace A] [BorelSpace A]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ] [LocallyCompactSpace Aˣ]

/-- If a continuous group automorphism of the units is induced in value coordinates by an
`F`-linear automorphism of the algebra, its Haar modulus is the modulus of that determinant. -/
theorem mulEquivHaarChar_units_eq_det
    (α : Aˣ ≃ₜ* Aˣ) (E : A ≃ₗ[F] A)
    (hα : ∀ g : Aˣ, (α g : A) = E (g : A)) :
    mulEquivHaarChar α = distribHaarChar F (LinearEquiv.det E) := by
  let _ : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  let _ : T2Space F := LocalFieldTopology.t2Space F
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  let _ : T2Space A := t2Space_of_finiteDimensional F A
  let _ : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  let _ : T2Space Aˣ := hval.isEmbedding.t2Space
  let _ : SecondCountableTopology Aˣ := hval.isEmbedding.secondCountableTopology
  let _ : CompactOpenExhaustion A := compactOpenExhaustion_of_finiteDimensional F A
  let _ : NonarchimedeanAddGroup A :=
    { toIsTopologicalAddGroup := inferInstance
      is_nonarchimedean := fun U hU => by
        obtain ⟨L, _, hLo, hLU⟩ := CompactOpenExhaustion.exists_subset U hU
        exact ⟨⟨L, hLo⟩, hLU⟩ }
  let _ : TotallyDisconnectedSpace A := inferInstance
  let _ : TotallyDisconnectedSpace Aˣ := hval.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  let μ : Measure A := addHaar
  obtain ⟨w, _, hw, hη⟩ := unitHaarDensity hval μ
  let η := (μ.comap Units.val).withDensity (fun g => (w g : ℝ≥0∞))
  let _ : η.IsHaarMeasure := hη
  let U : Set Aˣ := {g | w g = 1}
  have hU : IsOpen U := w.isLocallyConstant.isOpen_fiber 1
  have h1 : (1 : Aˣ) ∈ U := by
    change w 1 = 1
    exact ENNReal.coe_inj.mp (by simpa only [map_one, ENNReal.coe_one, inv_one] using hw 1)
  obtain ⟨K, hKc, hKi, hK⟩ := exists_compact_subset
    (hU.inter (hU.preimage α.continuous)) (show (1 : Aˣ) ∈ U ∩ α ⁻¹' U from ⟨h1, by simpa⟩)
  have hKα : α '' K ⊆ U := by rintro _ ⟨g, hg, rfl⟩; exact (hK hg).2
  have hKαc : IsCompact (α '' K) := hKc.image α.continuous
  have hloc (S : Set Aˣ) (hSm : MeasurableSet S) (hS : S ⊆ U) :
      η S = μ (Units.val '' S) := by
    change (μ.comap Units.val).withDensity _ S = _
    rw [withDensity_apply _ hSm,
      setLIntegral_congr_fun hSm (g := fun _ => 1) (fun g hg => by simp [show w g = 1 from hS hg]),
      setLIntegral_const, one_mul, hval.measurableEmbedding.comap_apply]
  let δ := mulEquivHaarChar α
  have hgscale : (δ : ℝ≥0∞) * η K = η (α '' K) := by
    have hαm : MeasurableEmbedding (α : Aˣ → Aˣ) :=
      α.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    have h := congrArg (fun ν : Measure Aˣ => ν K) (mulEquivHaarChar_smul_eq_comap η α)
    simpa only [δ, Measure.smul_apply, nnreal_smul_coe_apply, smul_eq_mul, hαm.comap_apply] using h
  let c := distribHaarChar F (LinearEquiv.det E)
  have hc : c ≠ 0 := (distribHaarChar_pos (A := F) (g := LinearEquiv.det E)).ne'
  have himg : Units.val '' (α '' K) = E '' (Units.val '' K) := by
    rw [image_image, image_image]
    exact congrArg (fun f : Aˣ → A => f '' K) (funext hα)
  have hca : Continuous E := IsModuleTopology.continuous_of_linearMap E.toLinearMap
  have hcm : MeasurableSet (Units.val '' (α '' K)) :=
    (hKαc.image Units.continuous_val).measurableSet
  have hpre : E ⁻¹' (Units.val '' (α '' K)) = Units.val '' K := by
    rw [himg, E.injective.preimage_image]
  have hascale : μ (Units.val '' K) = (↑c⁻¹ : ℝ≥0∞) * μ (Units.val '' (α '' K)) := by
    have h := congrArg (fun ν : Measure A => ν (Units.val '' (α '' K)))
      (map_linearEquiv_addHaar μ E)
    simpa only [Measure.map_apply hca.measurable hcm, hpre, Measure.smul_apply,
      nnreal_smul_coe_apply, smul_eq_mul, c] using h
  have hcomp : (c : ℝ≥0∞) * η K = η (α '' K) := by
    rw [hloc K hKc.measurableSet (fun _ hx => (hK hx).1),
      hloc (α '' K) hKαc.measurableSet hKα, hascale, ← mul_assoc,
      ← ENNReal.coe_mul, mul_inv_cancel₀ hc, ENNReal.coe_one, one_mul]
  have hK0 : η K ≠ 0 := (measure_pos_of_mem_nhds η (mem_interior_iff_mem_nhds.mp hKi)).ne'
  exact ENNReal.coe_inj.mp ((ENNReal.mul_left_inj hK0 hKc.measure_ne_top).mp (hgscale.trans hcomp.symm))

end Langlands.HarmonicAnalysis.UnitConjugation
