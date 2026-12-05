import Langlands.Analysis.SeveralComplex.BoundedKummerFunctions
import Langlands.Cohomology.ArtinComparison.NormalCrossingsLocalModel

/-! # Local freeness of bounded holomorphic functions

An adapted chart transfers the basis of bounded holomorphic functions on a finite covering
of a punctured polydisc to the covering of a strict normal crossings complement. -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Set Filter Topology
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Analysis.SeveralComplex

namespace Langlands.Cohomology.ArtinComparison

/-- Bounded holomorphic functions on a finite covering of a strict normal crossings
complement are locally free of finite rank. -/
theorem normalCrossingsLocallyFreeBoundedFunctions :
    NormalCrossingsLocallyFreeBoundedFunctionsStatement := by
  classical
  intro X R j hj T π hπ hfin r
  let : IsOpenImmersion j.left := hj.choose
  obtain ⟨C⟩ := nonempty_normalCrossingsChart hj r
  let jℂ := (schemePointTopCatFunctor ℂ ℂ).map j
  let ρ := π ≫ jℂ
  let V := C.chart.source
  let U := (jℂ : complexPoints X → complexPoints R) ⁻¹' V
  let E := (π : T → complexPoints X) ⁻¹' U
  let A := puncturedPolydisc C.S C.ε
  let p (t : E) := C.chart (ρ t.val)
  have hp_inv (t : E) : C.chart.symm (p t) = ρ t.val := C.chart.left_inv t.property
  have hE : IsOpen E := C.chart.open_source.preimage ρ.hom.continuous
  have hjemb : IsOpenEmbedding (jℂ : complexPoints X → complexPoints R) :=
    isOpenEmbedding_schemePointMap ℂ ℂ j
  have hball {z : Fin C.n → ℂ} : z ∈ C.chart.target ↔ ∀ i, ‖z i‖ < C.ε := by
    rw [C.target_eq, Metric.mem_ball, dist_zero_right, pi_norm_lt_iff C.ε_pos]
  have himage : C.chart '' (V ∩ range jℂ) = A := by
    ext z
    constructor
    · rintro ⟨y, ⟨hy, hyj⟩, rfl⟩
      exact ⟨hball.mp (C.chart.map_source hy), (C.mem_range_iff y hy).mp hyj⟩
    · intro hz
      have hzt := hball.mpr hz.1
      have hzs := C.chart.map_target hzt
      refine ⟨C.chart.symm z, ⟨hzs, (C.mem_range_iff _ hzs).mpr ?_⟩, C.chart.right_inv hzt⟩
      rw [C.chart.right_inv hzt]
      exact hz.2
  let F : U ≃ₜ A :=
    ((hjemb.isEmbedding.homeomorphImage U).trans
      (Homeomorph.setCongr image_preimage_eq_inter_range)).trans
        (C.chart.homeomorphOfImageSubsetSource inter_subset_left himage)
  have hpA (t : E) : p t ∈ A := (F ⟨π t.val, t.property⟩).property
  have hcovA : IsCoveringMap (fun t : E => (⟨p t, hpA t⟩ : A)) :=
    (hπ.restrictPreimage U).homeomorph_comp F
  have hp : Continuous p := continuous_subtype_val.comp hcovA.continuous
  have hcov : IsCoveringMapOn p A :=
    IsCoveringMapOn.of_isCoveringMap_subtype (isOpen_puncturedPolydisc C.S C.ε) hpA hcovA
  have hpfin (z : Fin C.n → ℂ) : (p ⁻¹' {z}).Finite := by
    by_cases hz : z ∈ range p
    · obtain ⟨t₀, rfl⟩ := hz
      have : Finite (↥((π : T → complexPoints X) ⁻¹' {π t₀.val})) := hfin _
      refine (Set.toFinite ((π : T → complexPoints X) ⁻¹' {π t₀.val})).of_injOn
        (f := Subtype.val) ?_ Subtype.val_injective.injOn
      intro t ht
      exact mem_singleton_iff.mpr (hjemb.injective (C.chart.injOn t.property t₀.property ht))
    · have h : p ⁻¹' {z} = ∅ := by
        exact eq_empty_iff_forall_notMem.2 fun t ht => hz ⟨t, ht⟩
      simp [h]
  obtain ⟨d, b, hb, hbound, hbasis⟩ := exists_bounded_covering_basis C.ε_pos hp hpA hcov hpfin
  let e (i : Fin d) (t : T) : ℂ := if h : t ∈ E then b i ⟨t, h⟩ else 0
  have he (i : Fin d) (t : E) : e i t.val = b i t := by simp only [e, dite_eq_left t.property]
  refine ⟨V, C.chart.open_source, C.mem_source, d, e, ?_, ?_⟩
  · intro i
    constructor
    · intro t ht
      let t' : E := ⟨t, ht⟩
      obtain ⟨G, hG, hbG⟩ := hb i t'
      let g (x : complexPoints X) := G (C.chart (jℂ x))
      refine ⟨g, (C.isComplexAnalyticAt_comp_iff (π t) ht g).2
        ⟨G, hG, Eventually.of_forall fun _ => rfl⟩, ?_⟩
      change {s : T | e i s = g (π s)} ∈ 𝓝 t'.val
      rw [← hE.isOpenEmbedding_subtypeVal.map_nhds_eq t']
      exact hbG.mono fun s hs => (he i s).trans hs
    · obtain ⟨B, hB⟩ := hbound i
      refine fun _ _ => ⟨univ, univ_mem, B, fun t ht => ?_⟩
      let t' : E := ⟨t, ht.2⟩
      change ‖e i t'.val‖ ≤ B
      rw [he]
      exact hB t'
  · intro V' hsub hV'
    let Ω := C.chart '' V'
    have hΩ : IsOpen Ω := C.chart.isOpen_image_of_subset_source hV' hsub
    have hΩball : Ω ⊆ Metric.ball 0 C.ε := by
      rintro _ ⟨y, hy, rfl⟩
      exact C.target_eq ▸ C.chart.map_source (hsub hy)
    have hΩiff (t : E) : p t ∈ Ω ↔ ρ t.val ∈ V' := by
      constructor
      · rintro ⟨y, hy, hy'⟩
        exact C.chart.injOn (hsub hy) t.property hy' ▸ hy
      · exact fun h => mem_image_of_mem _ h
    obtain ⟨hexpand, huniq⟩ := hbasis Ω hΩball hΩ
    constructor
    · intro f hf
      let f' (t : E) := f t.val
      have hf' (t : E) (ht : p t ∈ Ω) : IsCoveringAnalyticAt p f' t := by
        obtain ⟨g, hg, heq⟩ := hf.1 t.val ((hΩiff t).mp ht)
        obtain ⟨G, hG, hgG⟩ := (C.isComplexAnalyticAt_comp_iff (π t.val) t.property g).mp hg
        have hπt : Tendsto (fun s : E => π s.val) (𝓝 t) (𝓝 (π t.val)) :=
          (π.hom.continuous.comp continuous_subtype_val).continuousAt
        exact ⟨G, hG, ((continuous_subtype_val.continuousAt.eventually heq).and
          (hπt.eventually hgG)).mono fun _ hs => hs.1.trans hs.2⟩
      have hb' : IsLocallyBoundedOver p Ω f' := by
        rintro z ⟨y, hy, rfl⟩
        obtain ⟨N, hN, B, hB⟩ := hf.2 y hy
        refine ⟨C.chart.symm ⁻¹' N, C.chart.tendsto_symm (hsub hy) hN,
          B, fun t ht => hB t.val ⟨?_, (hΩiff t).mp ht.2⟩⟩
        have htN : C.chart.symm (p t) ∈ N := ht.1
        rwa [hp_inv] at htN
      obtain ⟨a', ha', hrepr⟩ := hexpand f' hf' hb'
      let a (i : Fin d) (y : complexPoints R) := a' i (C.chart y)
      refine ⟨a, fun i y hy => (C.isComplexAnalyticAt_iff y (hsub hy) (a i)).mpr
        ⟨a' i, ha' i _ (mem_image_of_mem _ hy), Eventually.of_forall fun _ => rfl⟩, ?_⟩
      intro t ht
      let t' : E := ⟨t, hsub ht⟩
      change f' t' = ∑ i, a' i (p t') * e i t'.val
      simpa only [he] using hrepr t' ((hΩiff t').mpr ht)
    · intro a ha hzero
      let a' (i : Fin d) := a i ∘ C.chart.symm
      have ha' (i : Fin d) : AnalyticOnNhd ℂ (a' i) Ω := by
        rintro z ⟨y, hy, rfl⟩
        obtain ⟨G, hG, h⟩ := (C.isComplexAnalyticAt_iff y (hsub hy) (a i)).mp (ha i y hy)
        apply hG.congr
        filter_upwards [(C.chart.tendsto_symm (hsub hy)).eventually h,
          C.chart.eventually_right_inverse' (hsub hy)] with z hz hz'
        change G z = a i (C.chart.symm z)
        rw [hz, hz']
      have hzero' (t : E) (ht : p t ∈ Ω) : ∑ i, a' i (p t) * b i t = 0 := by
        have h := hzero t.val ((hΩiff t).mp ht)
        simpa only [a', Function.comp_apply, hp_inv, he] using h
      intro i y hy
      simpa only [a', Function.comp_apply, C.chart.left_inv (hsub hy), Pi.zero_apply] using
        huniq a' ha' hzero' i (mem_image_of_mem _ hy)

end Langlands.Cohomology.ArtinComparison
