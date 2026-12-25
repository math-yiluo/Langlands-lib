import Langlands.Endoscopy.Generic.FramedPatch
import Langlands.Endoscopy.Generic.ExponentialVolumesProof
import Langlands.Endoscopy.Tempered.OrbitPatchLiftProof
import Langlands.HarmonicAnalysis.HaarLine.Quotient

/-! # The coordinate factor for a normalized orbital integral -/

noncomputable section
open scoped Topology NNReal
namespace Langlands.Endoscopy.Generic
open MulAction NormedSpace MeasureTheory MeasureTheory.Measure Filter Tempered HarmonicAnalysis
open QuotientIntegration ActionOrbital Module
universe g u

namespace FramedPatch

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F]
  [CompleteSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
  {E : Type} [NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E]

omit [IsUltrametricDist F] [CharZero F] [CompleteSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [FiniteDimensional F E] in
private theorem small (M : AddSubgroup E) (ho : IsOpen (M : Set E)) (hc : IsCompact (M : Set E))
    {W : Set E} (hw : W ∈ 𝓝 (0 : E)) {t : ℕ → Fˣ}
    (ht : Tendsto (fun n => (t n : F)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, (scaledSubgroup M (t n) : Set E) ⊆ W ∧
      IsOpen (scaledSubgroup M (t n) : Set E) ∧ IsCompact (scaledSubgroup M (t n) : Set E) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hw
  obtain ⟨D, hD⟩ := isBounded_iff_forall_norm_le.mp hc.isBounded
  have h : Tendsto (fun n => ‖(t n : F)‖ * D) atTop (𝓝 0) := by
    simpa using ht.norm.mul_const D
  filter_upwards [h.eventually (gt_mem_nhds hr)] with n hn
  have heq : (scaledSubgroup M (t n) : Set E) = (Homeomorph.smul (t n)) '' (M : Set E) := by
    ext x
    change (t n)⁻¹ • x ∈ M ↔ ∃ y ∈ M, t n • y = x
    constructor
    · exact fun hx => ⟨_,hx,smul_inv_smul _ _⟩
    · rintro ⟨y,hy,rfl⟩
      rwa [inv_smul_smul]
  rw [heq]
  refine ⟨?_,(Homeomorph.smul (t n)).isOpenMap _ ho,hc.image (Homeomorph.smul (t n)).continuous⟩
  rintro _ ⟨y,hy,rfl⟩
  apply hball
  change t n • y ∈ Metric.ball (0 : E) r
  rw [Metric.mem_ball,dist_zero_right,Units.smul_def,norm_smul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hD y hy) (norm_nonneg _)) hn

omit [IsUltrametricDist F] [CharZero F] in
private theorem scale [MeasurableSpace E] [BorelSpace E] (db : Measure E) [db.IsAddHaarMeasure]
    (M : AddSubgroup E) (ho : IsOpen (M : Set E)) (hc : IsCompact (M : Set E)) :
    ∃ b : ℝ≥0, b ≠ 0 ∧ (b : ℝ) = db.real (M : Set E) ∧ ∀ t : Fˣ,
      ((b⁻¹ • db).real (scaledSubgroup M t : Set E) : ℂ) = dilationRadius t ^ finrank F E := by
  let : IsModuleTopology F E := isModuleTopologyOfFiniteDimensional
  let b := (db (M : Set E)).toNNReal
  have hp := ho.measure_pos db ⟨0,M.zero_mem⟩
  have hb : b ≠ 0 := (ENNReal.toNNReal_pos hp.ne' hc.measure_ne_top).ne'
  have : (b⁻¹ • db).IsAddHaarMeasure := IsAddHaarMeasure.nnreal_smul db (inv_ne_zero hb)
  have hm : (b⁻¹ • db) (M : Set E) = 1 := by
    rw [Measure.smul_apply, ENNReal.smul_def, ENNReal.coe_inv hb,
      ENNReal.coe_toNNReal hc.measure_ne_top]
    exact ENNReal.inv_mul_cancel hp.ne' hc.measure_ne_top
  exact ⟨b,hb,rfl,SplitBC.StabilizerVolume.scaled _ M ho hm⟩

variable {A : Type u} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A] [FiniteDimensional F A]
  {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y] [MulAction G Y]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [FiniteDimensional F Y] in
private theorem frame [MeasurableSpace E] [BorelSpace E] (db : Measure E) [db.IsAddHaarMeasure]
    (i : Y →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G)
    (x : Y) (d : Y →ₗ[F] Y) (C : E →L[F] Y) (M : AddSubgroup E)
    [MeasurableSpace (stabilizer G x)] [BorelSpace (stabilizer G x)]
    (ds : Measure (stabilizer G x)) [ds.IsHaarMeasure] [ds.IsMulRightInvariant]
    (hi : Topology.IsEmbedding i) (he : 0 ∈ e.source) (h1 : e 0 = 1)
    (hrep : ∀ z ∈ e.source, ρ (e z) = exp (i z)) (hn : IsNilpotent (i x))
    (hact : ∀ g : G, i (g • x) = ρ g * i x * ρ g⁻¹)
    (hd : ∀ z, i (d z) = i x * i z - i z * i x)
    (hC : Function.Injective C) (hker : C.range = LinearMap.ker d)
    (ho : IsOpen (M : Set E)) (hc : IsCompact (M : Set E)) :
    (∃ V ∈ 𝓝 (0 : Y), ∀ z ∈ V, e z ∈ stabilizer G x → z ∈ C.range) ∧
    ∃ c : ℝ≥0, 0 < c ∧ ∃ W ∈ 𝓝 (0 : E), ∀ S ⊆ W, IsOpen S → IsCompact S →
      (c • ds).real {h : stabilizer G x | h.val ∈ (e ∘ C) '' S} = db.real S := by
  let : CompleteSpace E := FiniteDimensional.complete F E
  let H := stabilizer G x
  let p : E ≃L[F] LinearMap.ker d :=
    ((LinearEquiv.ofInjective C.toLinearMap hC).trans (LinearEquiv.ofEq _ _ hker)).toContinuousLinearEquiv
  obtain ⟨V,f,hvo,hv,hV,hstab,hf,hf1,hfe⟩ :=
    stabilizerExponential i ρ e x d hi.injective he h1 hrep hn hact hd
  refine ⟨⟨V,hvo.mem_nhds hv,fun z hz hg => hker.symm ▸ (hstab z hz).mp hg⟩,?_⟩
  let j := p.toHomeomorph.toOpenPartialHomeomorph.trans f
  have hj (z : E) (hz : z ∈ j.source) : p z ∈ f.source := hz.2
  have hj0 : 0 ∈ j.source := by
    refine ⟨Set.mem_univ _,?_⟩
    change p 0 ∈ f.source
    rw [map_zero,hf]
    exact hv
  have hj1 : j 0 = 1 := by
    change f (p 0) = 1
    rw [map_zero,hf1]
  have hje (z : E) (hz : z ∈ j.source) : (j z).val = e (C z) := hfe _ (hj z hz)
  have hjρ (z : E) (hz : z ∈ j.source) : (ρ.comp H.subtype) (j z) = exp ((i.comp C) z) := by
    change ρ (j z).val = exp (i (C z))
    rw [hje z hz]
    have h := hj z hz
    rw [hf] at h
    exact hrep _ (hV h)
  have hC' : Topology.IsClosedEmbedding C :=
    LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hC)
  obtain ⟨c,hc',W,hw,hW,hm⟩ :=
    exponentialHaar ds db (i.comp C) (ρ.comp H.subtype) j M (hi.comp hC'.isEmbedding)
      hj0 hj1 hjρ ho hc
  refine ⟨c,hc',W,hw,?_⟩
  intro S hs hso hsc
  have hjS : {h : H | h.val ∈ (e ∘ C) '' S} = j '' S := by
    ext g
    constructor
    · rintro ⟨z,hz,hg⟩
      exact ⟨z,hz,Subtype.ext ((hje z (hW (hs hz))).trans hg)⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z,hz,(hje z (hW (hs hz))).symm⟩
  rw [hjS]
  exact (hm S hs hso hsc).1

end FramedPatch

open FramedPatch in
theorem framedPatch : FramedPatchStatement.{g,u} := by
  intro F _ _ _ _ _ _ A _ _ _ _ G _ _ _ _ _ μ _ _ Y _ _ _ _ _ _ dY _ E _ _ _ _ _ db _
    i ρ e x d L R C w hi he h1 hrep hn hact hd hsec hlo hlc hR hC hker hμ q
  let : CompleteSpace Y := FiniteDimensional.complete F Y
  let H := stabilizer G x
  let M := L.comap C.toLinearMap.toAddMonoidHom
  have hC' : Topology.IsClosedEmbedding C :=
    LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hC)
  have hmo : IsOpen (M : Set E) := hlo.preimage hC'.continuous
  have hmc : IsCompact (M : Set E) := hC'.isCompact_preimage hlc
  have hdim : finrank F E = finrank F (LinearMap.ker d) :=
    ((LinearEquiv.ofInjective C.toLinearMap hC).trans (LinearEquiv.ofEq _ _ hker)).finrank_eq
  obtain ⟨a,ha,hav,hscale⟩ := scale (F := F) dY L hlo hlc
  obtain ⟨b,hb,hbv,hscale'⟩ := scale (F := F) db M hmo hmc
  have hq : q = ((↑(a / b : ℝ≥0) : ℝ) : ℂ) := by
    rw [NNReal.coe_div,hav,hbv,Complex.ofReal_div]
    rfl
  have hab := div_ne_zero ha hb
  refine ⟨hq.symm ▸ Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr hab),?_⟩
  obtain ⟨mQ,bQ,ν,⟨mH,bH,mulH,ds,hds,hds',hc⟩,hint,heval⟩ := hR
  obtain ⟨⟨V,hv,hstab⟩,c,hc',W,hw,hm⟩ :=
    frame db i ρ e x d C M ds hi he h1 hrep hn hact hd hC hker hmo hmc
  let r := 1 / (a / b) * (1 / c)
  have hr : 0 < r := (mul_pos (one_div_pos.mpr (pos_of_ne_zero hab)) (one_div_pos.mpr hc'))
  have hbase := hc.smul_smul (a := 1) one_ne_zero hc'.ne'
  rw [one_smul] at hbase
  have hnorm := hbase.smul_smul (a := 1) one_ne_zero hab
  rw [one_smul,smul_smul _ _ ν] at hnorm
  have hpatch := hbase.smul_smul (inv_ne_zero ha) (inv_ne_zero hb)
  rw [smul_smul _ _ ν, show a⁻¹ / b⁻¹ = 1 / (a / b) by rw [one_div,inv_div,inv_div_inv]] at hpatch
  have : (c • ds).IsHaarMeasure := IsHaarMeasure.nnreal_smul ds hc'.ne'
  have hnorm' := IsHaarMeasure.nnreal_smul (c • ds) hab
  let T : OrbitTerm μ Y :=
    ⟨x,w,mQ,bQ,r • ν,⟨mH,bH,mulH,(a / b) • (c • ds),hnorm',inferInstance,hnorm⟩,
      fun f => (hint f).smul_measure_nnreal⟩
  refine ⟨r,T,hr,rfl,rfl,?_,?_,?_,?_⟩
  · apply LinearMap.ext
    intro f
    change orbitalIntegral G x (r • ν) f = _
    rw [LinearMap.smul_apply,smul_eq_mul,heval,orbitalIntegral,orbitalIntegral,
      integral_smul_nnreal_measure,NNReal.smul_def,Complex.real_smul]
  · exact ⟨mQ,bQ,r • ν,T.compatible,T.integrable,fun _ => rfl⟩
  · refine ⟨mH,bH,mulH,(a / b) • (c • ds),hnorm',inferInstance,hnorm,W,hw,?_⟩
    intro S hs hso hsc
    change (((a / b) • (c • ds)).real {h : H | h.val ∈ (e ∘ C) '' S} : ℂ) = _
    rw [measureReal_nnreal_smul_apply,hm S hs hso hsc,Complex.ofReal_mul,hq]
  intro B t hbo hbc hmatch ht
  refine ⟨mH,bH,mulH,mQ,bQ,a⁻¹ • μ,IsHaarMeasure.nnreal_smul μ (inv_ne_zero ha),
    b⁻¹ • (c • ds),IsHaarMeasure.nnreal_smul (c • ds) (inv_ne_zero hb),inferInstance,
    r • ν,finrank F (LinearMap.ker d),hpatch,fun _ => rfl,?_⟩
  obtain ⟨U,hu,hmeasure⟩ := hμ
  obtain ⟨_,_,_,_,hsubgroup⟩ := exponentialVolumes i ρ e x d L μ ds hi he h1 hrep hn hact hd hlo hlc
  have hlift := orbitPatchLift i ρ e x d L B t hi he h1 hrep hact hd hsec hlo hlc hbo hbc hmatch ht
  filter_upwards [hlift,hsubgroup t ht,small L hlo hlc (inter_mem hu hv) ht,small M hmo hmc hw ht]
    with n hpiece hK hL hM
  obtain ⟨K,hK,hko,hkc,_,_⟩ := hK
  rw [← hK] at hpiece
  refine ⟨K,hko,hkc,hpiece,?_,?_⟩
  · rw [Nat.add_comm,LinearMap.finrank_range_add_finrank_ker,hK,measureReal_nnreal_smul_apply,
      hmeasure _ (hL.1.trans Set.inter_subset_left) hL.2.1 hL.2.2,← measureReal_nnreal_smul_apply]
    exact hscale (t n)
  have hmem (z : E) : z ∈ scaledSubgroup M (t n) ↔ C z ∈ scaledSubgroup L (t n) := by
    change C ((t n)⁻¹ • z) ∈ L ↔ (t n)⁻¹ • C z ∈ L
    rw [Units.smul_def,Units.smul_def,map_smul]
  have hset : {h : H | h.val ∈ K} = {h : H | h.val ∈ (e ∘ C) '' (scaledSubgroup M (t n) : Set E)} := by
    rw [show {h : H | h.val ∈ K} = (Subtype.val : H → G) ⁻¹' (K : Set G) from rfl,hK]
    ext h
    constructor
    · rintro ⟨y,hy,hyh⟩
      obtain ⟨z,rfl⟩ := hstab y (hL.1 hy).2 (hyh.symm ▸ h.property)
      exact ⟨z,(hmem z).mpr hy,hyh⟩
    · rintro ⟨z,hz,hzh⟩
      exact ⟨C z,(hmem z).mp hz,hzh⟩
  rw [hset,measureReal_nnreal_smul_apply,hm _ hM.1 hM.2.1 hM.2.2,← measureReal_nnreal_smul_apply,← hdim]
  exact hscale' (t n)

end Langlands.Endoscopy.Generic
