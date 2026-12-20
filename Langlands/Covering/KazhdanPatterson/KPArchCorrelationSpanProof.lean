import Langlands.Covering.KazhdanPatterson.KPArchCorrelationSpanStatement
import Langlands.Covering.KazhdanPatterson.KPArchTestSquareProof
import Langlands.Covering.KazhdanPatterson.KPArchMatrixChartProof
import Langlands.Global.SplitCoverLeftCosetProjection
import Langlands.Representation.Archimedean.DixmierMalliavin
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Factoring tests through a finite cover of a unit group -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open MeasureTheory Filter Function Set TopologicalSpace
open scoped Manifold ContDiff Topology ComplexConjugate Pointwise

namespace Langlands.KazhdanPatterson
open Langlands.Analysis Langlands.Archimedean

namespace CorrelationSpan

section Transport

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace E X] [ChartedSpace F Y]

/-- Push a test along a single sheet and extend by zero. -/
private theorem transport (e : OpenPartialHomeomorph X Y)
    (he : ∀ y ∈ e.target, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ e.symm y)
    (f : smoothCompactKernels E X) (hf : tsupport f.val ⊆ e.source) :
    ∃ g : smoothCompactKernels F Y, tsupport g.val ⊆ e '' tsupport f.val ∧
      ∀ x ∈ e.source, g.val (e x) = f.val x := by
  classical
  let g := e.target.indicator (f.val ∘ e.symm)
  have hc : IsCompact (e '' tsupport f.val) := f.property.2.image_of_continuousOn
    (e.continuousOn.mono hf)
  have hsub : tsupport g ⊆ e '' tsupport f.val := by
    refine closure_minimal (fun y hy => ?_) hc.isClosed
    have hyt : y ∈ e.target := by
      by_contra hn
      exact hy (Set.indicator_of_notMem hn _)
    refine ⟨e.symm y, subset_tsupport f.val ?_, e.right_inv hyt⟩
    simpa only [g, mem_support, Set.indicator_of_mem hyt, comp_apply] using hy
  have hsm : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ g := by
    refine contMDiff_of_tsupport fun y hy => ?_
    have hyt : y ∈ e.target := by
      obtain ⟨x, hx, rfl⟩ := hsub hy
      exact e.map_source (hf hx)
    refine ((f.property.1 _).comp y (he y hyt)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_target.mem_nhds hyt] with z hz
    exact Set.indicator_of_mem hz _
  refine ⟨⟨g, hsm, hc.of_isClosed_subset isClosed_closure hsub⟩, hsub, fun x hx => ?_⟩
  change g (e x) = _
  simp only [g, Set.indicator_of_mem (e.map_source hx), comp_apply, e.left_inv hx]

end Transport

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [ChartedSpace E G]
  [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]
  {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [CompleteSpace A]

local notation "Test" => ManifoldTestFunction 𝓘(ℝ, E) G
local notation "Kern" => smoothCompactKernels E G

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem sheet_inverse (q : G →* Aˣ) (hq : IsLocalHomeomorph q)
    (e : OpenPartialHomeomorph G Aˣ) (he : ⇑q = ⇑e) :
    ∀ y ∈ e.target, ContMDiffAt 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ e.symm y := by
  let U : Opens Aˣ := ⟨e.target, e.open_target⟩
  have hi : ∃ s ∈ 𝓝 (1 : G), Set.InjOn q s := by
    obtain ⟨s, ho, h1, hs⟩ := hq.isLocallyInjective 1
    exact ⟨s, ho.mem_nhds h1, hs⟩
  have hc : Continuous (fun y : U => e.symm y) := e.continuousOn_symm.domRestrict
  have ht : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ (fun y : U => e.symm y) := by
    apply (kpArchMatrixChart q hq.continuous hi _ hc).mpr
    have eq : q ∘ (fun y : U => e.symm y) = (Subtype.val : U → Aˣ) := by
      rw [he]
      exact funext fun y => e.right_inv y.property
    rw [eq]
    exact contMDiff_subtype_val
  intro y hy
  exact (contMDiffAt_subtype_iff (U := U) (f := e.symm) (x := ⟨y, hy⟩)).mp (ht _)

variable (μ : Measure G) [μ.IsHaarMeasure]
local notation "S" => Submodule.span ℂ (Set.range (kpManifoldCorrelation (E := E) μ))

private theorem polar (a b c d : ℂ) :
    conj a * d = (4 : ℂ)⁻¹ * ((conj (a+b) * (c+d) - conj (a-b) * (c-d)) -
      Complex.I * (conj (a+Complex.I*b) * (c+Complex.I*d) -
        conj (a-Complex.I*b) * (c-Complex.I*d))) := by
  simp only [map_add, map_sub, map_mul, Complex.conj_I]
  linear_combination (conj a * d / 2 - conj b * c / 2) * Complex.I_sq

omit [FiniteDimensional ℝ E] [SecondCountableTopology G] in
private theorem convolution_mem [μ.IsInvInvariant] (φ ψ : Kern) :
    (⟨_, (gardingKernelConvolution μ φ ψ).property⟩ : Test) ∈ S := by
  let s : Test := ⟨_, (adjointGardingKernel φ).property⟩
  let t : Test := ⟨ψ.val, ψ.property⟩
  let C := kpManifoldCorrelation (E := E) μ
  have hc (r : Test) : C r ∈ S := Submodule.subset_span ⟨r, rfl⟩
  have hi (r : Test) (x : G) : Integrable (fun y => star (r.val y) * r.val (y * x)) μ :=
    (r.contMDiff.continuous.star.mul (r.contMDiff.continuous.comp (continuous_id.mul
      continuous_const))).integrable_of_hasCompactSupport (r.hasCompactSupport.comp_left (star_zero ℂ)).mul_right
  have he : (⟨_, (gardingKernelConvolution μ φ ψ).property⟩ : Test) =
      (4 : ℂ)⁻¹ • ((C (s+t) - C (s-t)) - Complex.I •
        (C (s+Complex.I • t) - C (s-Complex.I • t))) := by
    apply Subtype.ext
    funext x
    change (∫ y, φ.val y * ψ.val (y⁻¹ * x) ∂μ) = (4 : ℂ)⁻¹ *
      (((C (s+t)).val x - (C (s-t)).val x) - Complex.I *
        ((C (s+Complex.I • t)).val x - (C (s-Complex.I • t)).val x))
    rw [← integral_inv_eq_self (fun y => φ.val y * ψ.val (y⁻¹ * x)) μ]
    simp only [inv_inv, C, kpManifoldCorrelation_apply]
    rw [← integral_sub (hi _ x) (hi _ x), ← integral_sub (hi _ x) (hi _ x),
      ← integral_const_mul, ← integral_sub ((hi _ x).sub' (hi _ x))
        (((hi _ x).sub' (hi _ x)).const_mul _), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    have h : conj (s.val y) = φ.val y⁻¹ := by
      change conj (conj (φ.val y⁻¹)) = _
      simp
    rw [← h]
    exact polar (s.val y) (t.val y) (s.val (y * x)) (t.val (y * x))
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.sub_mem _ (hc _) (hc _))
    (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hc _) (hc _))))

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem lift_sheet (q : G →* Aˣ) (hq : IsLocalHomeomorph q)
    (e : OpenPartialHomeomorph G Aˣ) (he : ⇑q = ⇑e)
    {T : Set G} (hT : T ⊆ e.source) (φ : smoothCompactKernels A Aˣ)
    (hφ : tsupport φ.val ⊆ q '' T) :
    ∃ F : Kern, tsupport F.val ⊆ T ∧ ∀ y ∈ T, F.val y = φ.val (q y) := by
  obtain ⟨s, ho, h1, hs⟩ := hq.isLocallyInjective 1
  have hq' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, A) ∞ q :=
    (kpArchMatrixChart q hq.continuous ⟨s, ho.mem_nhds h1, hs⟩ id continuous_id).mp contMDiff_id
  rw [he] at hφ hq' ⊢
  have ht : tsupport φ.val ⊆ e.target := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hφ hy
    exact e.map_source (hT hx)
  obtain ⟨F, hF, hval⟩ := transport (E := A) (F := E) e.symm (fun y _ => hq' y) φ ht
  refine ⟨F, ?_, fun y hy => ?_⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := hF hy
    obtain ⟨x, hx, rfl⟩ := hφ hz
    rwa [e.left_inv (hT hx)]
  · have h := hval (e y) (e.map_source (hT hy))
    rwa [e.left_inv (hT hy)] at h

section Integration
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
private theorem integral_sheet (q : G →* H) [Fintype q.ker] (hq : Continuous q)
    {T : Set G} (ht : InjOn q T) (F : G → ℂ) (hF : Continuous F) (hc : HasCompactSupport F)
    (hFT : support F ⊆ T) (f : H → ℂ) (hf : Continuous f) (hft : support f ⊆ q '' T)
    (he : ∀ y ∈ T, F y = f (q y)) :
    (∫ z, f z ∂μ.map q) = (Fintype.card q.ker : ℂ) * ∫ y, F y ∂μ := by
  classical
  have hp (k : q.ker) (y : G) : q (k.val * y) = q y := by
    rw [map_mul, MonoidHom.mem_ker.mp k.property, one_mul]
  have hsum (y : G) : f (q y) = ∑ k : q.ker, F (k.val * y) := by
    by_cases hy : q y ∈ q '' T
    · obtain ⟨z, hz, hzy⟩ := hy
      let k : q.ker := ⟨z * y⁻¹, MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, hzy, mul_inv_cancel])⟩
      have hk : k.val * y = z := inv_mul_cancel_right _ _
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _) ?_, hk, he z hz, hzy]
      intro l _ hl
      by_contra hn
      apply hl
      exact Subtype.ext (mul_right_cancel ((ht (hFT hn) hz ((hp l y).trans hzy.symm)).trans hk.symm))
    · rw [show f (q y) = 0 from by by_contra h; exact hy (hft h)]
      refine (Finset.sum_eq_zero fun k _ => ?_).symm
      by_contra hn
      exact hy ⟨_, hFT hn, hp k y⟩
  have hi (k : q.ker) : Integrable (fun y => F (k.val * y)) μ :=
    (hF.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
      (hc.comp_homeomorph (Homeomorph.mulLeft k.val))
  rw [integral_map hq.measurable.aemeasurable hf.aestronglyMeasurable]
  simp_rw [hsum]
  rw [integral_finsetSum _ (fun k _ => hi k)]
  simp only [integral_mul_left_eq_self F, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Integration

omit [FiniteDimensional ℝ E] [SecondCountableTopology G] in
private theorem convolution_sheet [MeasurableSpace Aˣ] [BorelSpace Aˣ]
    (q : G →* Aˣ) [Fintype q.ker] (hq : Continuous q) [(μ.map q).IsHaarMeasure]
    {U T V : Set G} (hu : InjOn q U) (ht : InjOn q T) (hm : T * V ⊆ U)
    (φ ψ : smoothCompactKernels A Aˣ) (hφ : tsupport φ.val ⊆ q '' T)
    (hψ : tsupport ψ.val ⊆ q '' V) (F P : Kern)
    (hF : tsupport F.val ⊆ T) (hFe : ∀ y ∈ T, F.val y = φ.val (q y))
    (hP : tsupport P.val ⊆ V) (hPe : ∀ y ∈ V, P.val y = ψ.val (q y))
    (x : G) (hx : x ∈ U) :
    (gardingKernelConvolution (μ.map q) φ ψ).val (q x) =
      (Fintype.card q.ker : ℂ) * (gardingKernelConvolution μ F P).val x := by
  rw [gardingKernelConvolution_apply, gardingKernelConvolution_apply]
  refine integral_sheet μ q hq ht _
    (F.property.1.continuous.mul (P.property.1.continuous.comp (continuous_inv.mul continuous_const)))
    F.property.2.mul_right (fun _ hy => hF (subset_tsupport _ (left_ne_zero_of_mul hy))) _
    (φ.property.1.continuous.mul (ψ.property.1.continuous.comp (continuous_inv.mul continuous_const)))
    (fun _ hy => hφ (subset_tsupport _ (left_ne_zero_of_mul hy))) ?_
  intro y hy
  change F.val y * P.val (y⁻¹ * x) = _
  rw [hFe y hy, ← map_inv, ← map_mul]
  by_cases hv : y⁻¹ * x ∈ V
  · rw [hPe _ hv]
  have h0 : P.val (y⁻¹ * x) = 0 := image_eq_zero_of_notMem_tsupport (fun h => hv (hP h))
  have h1 : ψ.val (q (y⁻¹ * x)) = 0 := by
    by_contra hn
    obtain ⟨z, hz, he⟩ := hψ (subset_tsupport _ hn)
    have heq : y * z = x := hu (hm (Set.mul_mem_mul hy hz)) hx (by rw [map_mul, he, ← map_mul, mul_inv_cancel_left])
    exact hv (by rwa [← heq, inv_mul_cancel_left])
  rw [h0, h1]

omit [FiniteDimensional ℝ E] [SecondCountableTopology G] in
private theorem convolution_zero {U T V : Set G} (hm : T * V ⊆ U) (F P : Kern)
    (hF : tsupport F.val ⊆ T) (hP : tsupport P.val ⊆ V) (x : G) (hx : x ∉ U) :
    (gardingKernelConvolution μ F P).val x = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with y
  by_contra h
  exact hx (hm (Set.mem_mul.mpr ⟨y, hF (subset_tsupport _ (left_ne_zero_of_mul h)), y⁻¹ * x,
    hP (subset_tsupport _ (right_ne_zero_of_mul h)), mul_inv_cancel_left _ _⟩))

omit [SecondCountableTopology G] in
private theorem local_span [μ.IsInvInvariant] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
    (q : G →* Aˣ) [Fintype q.ker] (hq : IsLocalHomeomorph q) [(μ.map q).IsHaarMeasure]
    (e d : OpenPartialHomeomorph G Aˣ) (he : ⇑q = ⇑e) (hd : ⇑q = ⇑d)
    {T V : Set G} (ht : T ∈ 𝓝 (1 : G)) (hT : T ⊆ d.source) (hV : V ⊆ e.source)
    (hm : T * V ⊆ e.source) (f : Test) (hf : tsupport f.val ⊆ V) : f ∈ S := by
  have hu : InjOn q e.source := he.symm ▸ e.injOn
  have htq : InjOn q T := by rw [hd]; exact d.injOn.mono hT
  have hqt : q '' T ∈ 𝓝 1 := (map_one q) ▸ hq.isOpenMap.image_mem_nhds ht
  obtain ⟨b, hb, hbv⟩ := transport e (sheet_inverse q hq e he)
    (⟨f.val, f.property⟩ : Kern) (hf.trans hV)
  rw [← he] at hb hbv
  obtain ⟨n, φ, ψ, hφψ, heq⟩ := exists_eq_sum_gardingKernelConvolution_units (μ.map q) hqt b
  have hψ (i : Fin n) : tsupport (ψ i).val ⊆ q '' V :=
    (hφψ i).2.trans (hb.trans (image_mono hf))
  choose F hF hFe using fun i => lift_sheet (E := E) q hq d hd hT (φ i) (hφψ i).1
  choose P hP hPe using fun i => lift_sheet (E := E) q hq e he hV (ψ i) (hψ i)
  let r (i : Fin n) : Test := ⟨_, (gardingKernelConvolution μ (F i) (P i)).property⟩
  have h : f = (Fintype.card q.ker : ℂ) • ∑ i, r i := by
    apply Subtype.ext
    funext x
    simp only [Submodule.coe_smul_of_tower, Submodule.coe_sum, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, Finset.mul_sum]
    by_cases hx : x ∈ e.source
    · have heval := congrArg (fun b : smoothCompactKernels A Aˣ => b.val (q x)) heq
      simp only [Submodule.coe_sum, Finset.sum_apply] at heval
      refine (hbv x hx).symm.trans (heval.trans (Finset.sum_congr rfl fun i _ => ?_))
      exact convolution_sheet μ q hq.continuous hu htq hm (φ i) (ψ i) (hφψ i).1
        (hψ i) (F i) (P i) (hF i) (hFe i) (hP i) (hPe i) x hx
    · rw [image_eq_zero_of_notMem_tsupport (f := f.val) (fun h => hx (hV (hf h)))]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      exact mul_eq_zero_of_right _ (convolution_zero μ hm (F i) (P i) (hF i) (hP i) x hx)
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => convolution_mem μ (F i) (P i))

private theorem span_all [μ.IsInvInvariant]
    (q : G →* Aˣ) (hq : IsLocalHomeomorph q) (hs : Surjective q)
    (hk : (q.ker : Set G).Finite) (f : Test) : f ∈ S := by
  classical
  let : MeasurableSpace Aˣ := borel Aˣ
  have : BorelSpace Aˣ := ⟨rfl⟩
  let : Fintype q.ker := hk.fintype
  have hp := Global.isProperMap_groupHom_of_finiteKernel hq.continuous hq.isOpenMap hs hk
  have : (μ.map q).IsHaarMeasure := Measure.isHaarMeasure_map μ q hq.continuous hs
    (isProperMap_iff_tendsto_cocompact.mp hp).2
  obtain ⟨d, h1, hd⟩ := hq 1
  have hloc (x : G) : ∃ V : Opens G, x ∈ V ∧ ∀ g : Test, tsupport g.val ⊆ V → g ∈ S := by
    obtain ⟨e, hx, he⟩ := hq x
    have hmul : (fun p : G × G => p.1 * p.2) ⁻¹' e.source ∈ 𝓝 (1 : G) ×ˢ 𝓝 x := by
      rw [← nhds_prod_eq]
      exact (continuous_fst.mul continuous_snd).continuousAt.preimage_mem_nhds
        (e.open_source.mem_nhds (by simpa using hx))
    obtain ⟨T, ht, W, hw, hm⟩ := Filter.mem_prod_iff.mp hmul
    obtain ⟨V, hv, ho, hxv⟩ := mem_nhds_iff.mp (inter_mem hw (e.open_source.mem_nhds hx))
    refine ⟨⟨V,ho⟩, hxv, fun g hg => local_span μ q hq e d he hd
      (inter_mem ht (d.open_source.mem_nhds h1)) inter_subset_right
      (hv.trans inter_subset_right) ?_ g hg⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact hm (show (a,b) ∈ T ×ˢ W from ⟨ha.1, (hv hb).1⟩)
  choose V hV hlocV using hloc
  have hcover : tsupport f.val ⊆ ⋃ x : G, (V x : Set G) :=
    fun x _ => mem_iUnion.mpr ⟨x, hV x⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E)
    (isClosed_tsupport (f := f.val)) (fun x => (V x : Set G)) (fun x => (V x).isOpen) hcover
  let t (i : G) : Test :=
    ⟨fun y => f.val y * (ρ i y : ℂ),
      (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
        (f.contMDiff.prodMk_space (Complex.ofRealCLM.contDiff.contMDiff.comp (ρ i).contMDiff)),
      f.hasCompactSupport.mul_right⟩
  have ht (i : G) : tsupport (t i).val ⊆ V i :=
    tsupport_mul_subset_right.trans ((tsupport_comp_subset Complex.ofReal_zero (ρ i)).trans (hρ i))
  have hfinite := ρ.locallyFinite.finite_nonempty_inter_compact f.hasCompactSupport
  let J := hfinite.toFinset
  have hsum : ∑ i ∈ J, t i = f := by
    apply Subtype.ext
    funext y
    simp only [Submodule.coe_sum, Finset.sum_apply]
    change (∑ i ∈ J, f.val y * (ρ i y : ℂ)) = f.val y
    by_cases hy : y ∈ tsupport f.val
    · have hJ : ρ.finsupport y ⊆ J := by
        intro i hi
        exact hfinite.mem_toFinset.mpr ⟨y, (ρ.mem_finsupport y).mp hi, hy⟩
      rw [← Finset.mul_sum, ← Complex.ofReal_sum, ρ.sum_finsupport' y hy hJ, Complex.ofReal_one,
        mul_one]
    · have hz : f.val y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [hz]
  rw [← hsum]
  exact Submodule.sum_mem _ fun i _ => hlocV i _ (ht i)

end CorrelationSpan

/-- The lifted factorizations and polarization span all archimedean tests. -/
theorem kpArchCorrelationSpan : KPArchCorrelationSpanStatement := by
  intro E _ _ _ G _ _ _ _ _ _ _ _ _ _ A _ _ _ _ q hq hs hk μ _ _ f
  exact CorrelationSpan.span_all μ q hq hs hk f

end Langlands.KazhdanPatterson
