import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOpenCellSectionsStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalNonvanishingProof
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOppositeSection
import Langlands.Representation.RealReductive.NilradicalConjugationHaar

/-! # Prescribed smooth sections on a Jacquet cell -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.LinearLieGroup MeasureTheory Filter Set
open scoped _root_.Topology ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v b

/-- A single normalized test profile works for every exponent and smooth vector. -/
theorem openCellJacquetSections : OpenCellJacquetSections.{u,v,b} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ _ _ R B P U c χ σ hc
  have _ := R.t2Space
  have _ := R.locallyCompactSpace
  have _ := R.secondCountableTopology
  have _ := c.haar
  let N := P.coverNbar (MonoidHom.id G)
  let e : c.domain ≃ₜ N := cellChart c hc.opposite
  let ι (g : G) : 𝔸 := R.toUnits g
  let j (n : c.domain) := ι (e n)
  have hj : Topology.IsEmbedding j :=
    ((Units.isOpenEmbedding_val.isEmbedding.comp R.isEmbedding).comp
      Topology.IsEmbedding.subtypeVal).comp e.isEmbedding
  let ψ (n : c.domain) := (χ (Subgroup.inclusion c.le n) : ℂ)⁻¹
  have hψ : Continuous ψ :=
    (hc.continuous.comp (continuous_subtype_val.subtype_mk _)).inv₀ (fun _ => Units.ne_zero _)
  have hψ1 : ψ 1 = 1 := by simp [ψ]
  have hopen : IsOpen {n | 0 < (ψ n).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hψ)
  obtain ⟨V,hV,hpre⟩ := hj.isInducing.isOpen_iff.mp hopen
  have h1 : V ∩ range (Units.val : 𝔸ˣ → 𝔸) ∈ 𝓝 (j 1) := by
    refine (hV.inter Units.isOpenEmbedding_val.isOpen_range).mem_nhds
      ⟨?_, R.toUnits (e 1), rfl⟩
    change (1 : c.domain) ∈ j ⁻¹' V
    rw [hpre]
    simp [hψ1]
  obtain ⟨β, hβV, hβc, hβd, hβr, hβ1⟩ := exists_contDiff_tsupport_subset (n := ⊤) h1
  have hN : IsClosed (N : Set G) := by
    dsimp [N]
    rw [P.coverNbar_id]
    exact P.oppositePair.isClosed_nilradicalSubgroup
  have hK := R.isCompact_preimage_coe_toUnits hβc (hβV.trans inter_subset_right)
  have hb : HasCompactSupport (fun n : N => (β (ι n) : ℂ)) := by
    refine HasCompactSupport.intro (hN.isClosedEmbedding_subtypeVal.isCompact_preimage hK) ?_
    intro n hn
    have h : β (ι n) = 0 := by_contra fun h => hn (subset_tsupport _ h)
    rw [h, Complex.ofReal_zero]
  let f (n : c.domain) : ℂ := β (j n) * ψ n
  have hfc : Continuous f :=
    (Complex.continuous_ofReal.comp (hβd.continuous.comp hj.continuous)).mul hψ
  have hfs : HasCompactSupport f := (hb.comp_homeomorph e).mul_right
  let I := ∫ n, f n ∂c.μ
  have hI : I ≠ 0 := by
    have hnn (n : c.domain) : 0 ≤ (f n).re := by
      rw [show f n = (β (j n) : ℂ) * ψ n from rfl, Complex.re_ofReal_mul]
      by_cases h : β (j n) = 0
      · rw [h,zero_mul]
      have hn : n ∈ j ⁻¹' V := (hβV (subset_tsupport _ h)).1
      rw [hpre] at hn
      exact mul_nonneg (hβr ⟨_,rfl⟩).1 (le_of_lt hn)
    have hpos : 0 < (∫ n, (f n).re ∂c.μ) := by
      apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1)
        (Complex.continuous_re.comp hfc) (hfs.comp_left Complex.zero_re) hnn
      simp [f, hψ1, hβ1]
    have he : I.re = ∫ n, (f n).re ∂c.μ :=
      (Complex.reCLM.integral_comp_comm (hfc.integrable_of_hasCompactSupport hfs)).symm
    exact fun h => by rw [← he, h, Complex.zero_re] at hpos; exact lt_irrefl _ hpos
  let φ (y : 𝔸) : ℂ := I⁻¹ * (β y : ℂ)
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hβd)
  have hφc : HasCompactSupport (fun n : N => φ (ι n)) := hb.mul_left
  refine ⟨φ ∘ j, hφ.continuous.comp hj.continuous, hφc.comp_homeomorph e, ?_, ?_⟩
  · change ∫ n, φ (j n) * ψ n ∂c.μ = 1
    simp only [φ, mul_assoc, integral_const_mul]
    exact inv_mul_cancel₀ hI
  · intro x v hv
    obtain ⟨F,hF⟩ := P.exists_section_on_opposite σ x c.long hφ hφc hv
    refine ⟨F, fun n => ?_⟩
    have he : c.long * (e n).val = n.val⁻¹ * c.long := by
      change c.long * (c.long⁻¹ * n.val⁻¹ * c.long) = _
      group
    rw [← he]
    exact hF (e n)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
