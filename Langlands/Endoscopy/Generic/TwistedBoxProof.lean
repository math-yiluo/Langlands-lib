import Langlands.Endoscopy.Generic.TwistedBox
import Langlands.HarmonicAnalysis.Distribution.RenardHaarDensityProof
import Langlands.HarmonicAnalysis.Distribution.RenardEssentialProductsKernels

/-! # The normalized first factor on a local product -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis MeasureTheory Filter
open scoped _root_.Topology
universe g h m

set_option maxHeartbeats 600000 in
theorem twistedBox : TwistedBoxStatement.{g,h,m} := by
  classical
  intro G _ _ _ _ _ _ H _ _ _ _ _ _ _ _ M _ _ μ _ ν _ θ ι V δ P g r hf hd hi hθ h0 hr hU
  obtain ⟨U,hU,hinj⟩ := hU
  obtain ⟨W,hW,O,hO,hs⟩ := mem_nhds_prod_iff.mp (r.open_source.mem_nhds h0)
  refine ⟨W ∩ U,inter_mem hW hU,?_⟩
  intro A hA hac hao ha b
  obtain ⟨K,-,hl,hrr⟩ := Distribution.RenardEssentialProducts.exists_biInvariant b
  obtain ⟨B,hbc,hbo,h1,hB⟩ := HarmonicAnalysis.exists_compact_clopen
    (inter_mem hO (K.isOpen.mem_nhds K.one_mem))
  have hsrc : A ×ˢ B ⊆ r.source := fun _ h => hs ⟨(ha h.1).1,(hB h.2).1⟩
  let J := r '' (A ×ˢ B)
  have hjc : IsCompact J := (hac.prod hbc).image_of_continuousOn (r.continuousOn.mono hsrc)
  have hjo : IsClopen J := ⟨hjc.isClosed,r.isOpen_image_of_subset_source (hao.prod hbo.isOpen) hsrc⟩
  have hj : J.Nonempty := (hA.prod (show B.Nonempty from ⟨1,h1⟩)).image r
  have hmem (a : G) : a ∈ J ↔ ∃ x ∈ A, ∃ k ∈ B, g x * ι k = a := by
    constructor
    · rintro ⟨⟨x,k⟩,hp,rfl⟩
      exact ⟨x,hp.1,k,hp.2,(hr _ (hsrc hp)).symm⟩
    · rintro ⟨x,hx,k,hk,rfl⟩
      exact ⟨(x,k),⟨hx,hk⟩,hr _ (hsrc ⟨hx,hk⟩)⟩
  have hdef (a : G) (k : H) : a * ι k * (θ (a * ι k))⁻¹ = a * (θ a)⁻¹ := by
    rw [map_mul,hθ,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
  have hfiber (x : M) (hx : x ∈ A) (j : H) : g x * ι j ∈ J ↔ j ∈ B := by
    refine ⟨fun h => ?_,fun h => (hmem _).mpr ⟨x,hx,j,h,rfl⟩⟩
    obtain ⟨y,hy,k,hk,hyk⟩ := (hmem _).mp h
    have he : y = x := by
      apply hinj (ha hy).2 (ha hx).2
      change g y * (θ (g y))⁻¹ = g x * (θ (g x))⁻¹
      rw [← hdef (g y) k,hyk,hdef]
    subst y
    rwa [← hi (mul_left_cancel hyk)]
  let w := Hecke.TestFunction.characteristic hjo hjc
  let d := (Distribution.ofMeasure μ w)⁻¹
  have hw : Distribution.ofMeasure μ w ≠ 0 :=
    Distribution.RenardHaar.ofMeasure_characteristic_ne_zero μ hjo hjc hj
  let u : SchwartzBruhat G := d • w
  have hu (a : G) : u a = d * J.indicator (fun _ => (1 : ℂ)) a := rfl
  have hν : (ν.real B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos
    (hbo.isOpen.measure_pos ν ⟨1,h1⟩).ne' hbc.measure_lt_top.ne).ne'
  refine ⟨u,(δ : ℂ)⁻¹ * ((ν.real B : ℂ) * d),?_,?_,?_,?_⟩
  · rw [show u = d • w from rfl,map_smul,smul_eq_mul]
    exact inv_mul_cancel₀ hw
  · exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hd)) (mul_ne_zero hν (inv_ne_zero hw))
  · intro y hy
    obtain ⟨a,ha',z,hz,-,rfl⟩ := (hf u b).1 y hy
    have hJ : a ∈ J := by
      by_contra h
      exact ha' (by rw [hu,Set.indicator_of_notMem h,mul_zero])
    obtain ⟨x,hx,k,hk,rfl⟩ := (hmem _).mp hJ
    refine ⟨x,hx,k * z * k⁻¹,?_,?_⟩
    · have hkb := (hB hk).2
      change b (k * z * k⁻¹) ≠ 0
      rw [hrr _ (K.inv_mem hkb),hl _ hkb]
      exact hz
    · rw [map_mul,map_mul,map_inv,map_mul,hθ,mul_inv_rev]
      simp only [mul_assoc]
  · intro x hx z hz
    have he : (fun j => u (g x * ι j) * b (j⁻¹ * z * j)) =
        B.indicator (fun _ => d * b z) := by
      funext j
      rw [hu]
      by_cases hj : j ∈ B
      · have hk := (hB hj).2
        rw [Set.indicator_of_mem ((hfiber x hx j).mpr hj),Set.indicator_of_mem hj,mul_one,
          hrr _ hk,hl _ (K.inv_mem hk)]
      · rw [Set.indicator_of_notMem (mt (hfiber x hx j).mp hj),Set.indicator_of_notMem hj,
          mul_zero,zero_mul]
    rw [(hf u b).2 _ z hz,he,integral_indicator_const _ hbo.isOpen.measurableSet,Complex.real_smul]
    simp only [mul_assoc]

end Langlands.Endoscopy.Generic
