import Langlands.Endoscopy.Tempered.StabilizerFrameStatement
import Langlands.Endoscopy.Tempered.AdjointSlicesProof
import Langlands.Endoscopy.Tempered.ExponentialHaarProof

/-! # Haar measure on a stabilizer via the linear centralizer -/

noncomputable section
open scoped Topology NNReal
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis MulAction

namespace StabilizerFrame

private theorem restrictFrame {B Y G : Type*} [TopologicalSpace B] [TopologicalSpace Y]
    [TopologicalSpace G] [Nonempty B] [Group G] (H : Subgroup G) (C : B → Y)
    (hC : Topology.IsEmbedding C) (e : OpenPartialHomeomorph Y G)
    (h : ∀ z ∈ e.source, e z ∈ H ↔ z ∈ Set.range C) :
    ∃ f : OpenPartialHomeomorph B H, f.source = C ⁻¹' e.source ∧
      ∀ b ∈ f.source, (f b).val = e (C b) := by
  let f (b : B) := Function.invFun (Subtype.val : H → G) (e (C b))
  let j (g : H) := Function.invFun C (e.symm g.val)
  have hf (b : B) (hb : C b ∈ e.source) : (f b).val = e (C b) :=
    Function.invFun_eq ⟨⟨_, (h _ hb).mpr ⟨b, rfl⟩⟩, rfl⟩
  have hj (g : H) (hg : g.val ∈ e.target) : C (j g) = e.symm g.val := by
    apply Function.invFun_eq
    exact (h _ (e.map_target hg)).mp (by rw [e.right_inv hg]; exact g.property)
  have hm (b : B) (hb : C b ∈ e.source) : (f b).val ∈ e.target :=
    (hf _ hb).symm ▸ e.map_source hb
  have hk (g : H) (hg : g.val ∈ e.target) : C (j g) ∈ e.source :=
    (hj _ hg).symm ▸ e.map_target hg
  let a : OpenPartialHomeomorph B H := {
    toFun := f
    invFun := j
    source := C ⁻¹' e.source
    target := Subtype.val ⁻¹' e.target
    map_source' := fun {b} hb => hm b hb
    map_target' := fun {g} hg => hk g hg
    left_inv' := fun b hb => hC.injective (by rw [hj _ (hm b hb), hf b hb, e.left_inv hb])
    right_inv' := fun g hg => Subtype.ext (by rw [hf _ (hk g hg), hj g hg, e.right_inv hg])
    continuousOn_toFun := Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
      ((e.continuousOn.comp hC.continuous.continuousOn (fun _ hb => hb)).congr hf)
    continuousOn_invFun := hC.continuousOn_iff.mpr
      ((e.symm.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hg => hg)).congr hj)
    open_source := e.open_source.preimage hC.continuous
    open_target := e.open_target.preimage continuous_subtype_val }
  exact ⟨a, rfl, hf⟩

variable {F : Type*} [NontriviallyNormedField F] {B : Type*} [NormedAddCommGroup B]
  [NormedSpace F B]

private theorem scaling [ValuativeRel F] [IsNonarchimedeanLocalField F] [CompleteSpace F]
    [FiniteDimensional F B] [MeasurableSpace B] [BorelSpace B]
    (db : Measure B) [db.IsAddHaarMeasure] (L : B ≃ₗ[F] B) {M : Set B} (ho : IsOpen M) :
    (db.real (L '' M) : ℂ) = dilationRadius (LinearEquiv.det L) * (db.real M : ℂ) := by
  let : IsModuleTopology F B := isModuleTopologyOfFiniteDimensional
  have he : L '' M = L.symm ⁻¹' M := by
    ext b
    constructor
    · rintro ⟨z,hz,rfl⟩
      simpa only [Set.mem_preimage, LinearEquiv.symm_apply_apply] using hz
    · exact fun hb => ⟨L.symm b,hb,L.apply_symm_apply b⟩
  have hh : db (L '' M) = db.map L.symm M := by
    rw [he,Measure.map_apply (show Measurable L.symm from L.symm.toContinuousLinearEquiv.continuous.measurable) ho.measurableSet]
  rw [map_linearEquiv_addHaar, LinearEquiv.det_symm, map_inv,
    show (distribHaarChar F (LinearEquiv.det L)⁻¹)⁻¹ = distribHaarChar F (LinearEquiv.det L) by
      apply inv_eq_of_mul_eq_one_right
      rw [← map_mul, inv_mul_cancel, map_one], Measure.smul_apply] at hh
  simp [measureReal_def, hh, dilationRadius, ENNReal.smul_def]

end StabilizerFrame

open StabilizerFrame in
theorem stabilizerFrame : StabilizerFrameStatement := by
  intro F _ _ _ _ _ _ G _ _ _ _ _ μ Y _ _ _ R _ _ _ _ B _ _ _ _ _ _ db _
    T i ρ e C hi he he0 hexp ha hinj hcentral
  let H := stabilizer G T.x
  have hC : Topology.IsEmbedding C :=
    (LinearMap.isClosedEmbedding_of_injective (f := C.toLinearMap)
      (LinearMap.ker_eq_bot.mpr hinj)).isEmbedding
  obtain ⟨U, ho, h0, hu⟩ := AdjointSlices.exp_centralizer F (R := R)
  let E := e.restrOpen (i ⁻¹' U) (ho.preimage i.continuous)
  have hfix (z : Y) (hz : z ∈ E.source) : E z ∈ H ↔ z ∈ Set.range C := by
    change e z • T.x = T.x ↔ z ∈ C.range
    rw [← hi.injective.eq_iff, ha, ← hcentral, ← hu _ hz.2, ← hexp z hz.1]
    exact Units.mul_inv_eq_iff_eq_mul (ρ.toHomUnits (e z))
  obtain ⟨f, hsrc, hf⟩ := restrictFrame H C hC E hfix
  have hf0 : 0 ∈ f.source := by
    rw [hsrc, Set.mem_preimage, map_zero]
    exact ⟨he, show i 0 ∈ U by rwa [map_zero]⟩
  have hf1 : f 0 = 1 := by
    apply Subtype.ext
    rw [hf 0 hf0, map_zero]
    exact he0
  have hfe (b : B) (hb : b ∈ f.source) : (ρ.comp H.subtype) (f b) =
      NormedSpace.exp ((i.comp C) b) := by
    change ρ (f b).val = _
    rw [hf _ hb]
    rw [hsrc] at hb
    exact hexp _ hb.1
  let _ := T.space
  let _ := T.borel
  obtain ⟨m, borel, mul, dh, haar, right, hcompat⟩ := T.compatible
  let : CompleteSpace B := FiniteDimensional.complete F B
  let : ProperSpace B := FiniteDimensional.proper F B
  let L := IsUltrametricDist.closedBall_openAddSubgroup B (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨c, hc, V, hV, hsub, hm⟩ := exponentialHaar dh db (i.comp C) (ρ.comp H.subtype)
    f L.toAddSubgroup (hi.comp hC) hf0 hf1 hfe L.isOpen (isCompact_closedBall (0 : B) 1)
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  have hmass (S : Set B) (hs : S ⊆ V) (hos : IsOpen S) (hks : IsCompact S) :
      (dh.real {h : H | (h : G) ∈ (e ∘ C) '' S} : ℂ) = ((c : ℝ)⁻¹ : ℝ) * (db.real S : ℂ) := by
    have him : {h : H | (h : G) ∈ (e ∘ C) '' S} = f '' S := by
      ext g
      constructor
      · rintro ⟨b, hb, hbg⟩
        exact ⟨b, hb, Subtype.ext ((hf b (hsub (hs hb))).trans hbg)⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨b, hb, (hf b (hsub (hs hb))).symm⟩
    rw [him, ← (hm _ hs hos hks).1, measureReal_nnreal_smul_apply,
      Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc'.ne',
      Complex.ofReal_one, one_mul]
  refine ⟨(c : ℝ)⁻¹, inv_pos.mpr hc', ⟨m, borel, mul, dh, haar, right, hcompat, V, hV,
    hmass⟩, fun A => ?_⟩
  have hcA := A.toContinuousLinearEquiv.continuous
  refine ⟨m, borel, mul, dh, haar, right, hcompat, A ⁻¹' V,
    hcA.continuousAt.preimage_mem_nhds (by rwa [map_zero]), ?_⟩
  intro S hs hos hks
  have hoA := A.toContinuousLinearEquiv.toHomeomorph.isOpenMap S hos
  have hh := hmass (A '' S) (Set.image_subset_iff.mpr hs) hoA (hks.image hcA)
  rw [Set.image_image, scaling db A hos, ← mul_assoc] at hh
  exact hh

end Langlands.Endoscopy.Tempered
