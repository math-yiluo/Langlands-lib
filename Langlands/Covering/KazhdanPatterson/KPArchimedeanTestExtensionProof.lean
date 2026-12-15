import Langlands.Covering.KazhdanPatterson.KPArchimedeanTestExtensionStatement
import Langlands.Covering.KazhdanPatterson.KPArchimedeanOpenProductProof
import Langlands.Covering.KazhdanPatterson.KPPureArchimedeanCoverProof
import Langlands.Analysis.OpenProductTestProof
import Langlands.Covering.InfiniteCoverPlotProof

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open Filter Topology MeasureTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold
namespace Langlands.KazhdanPatterson
open Langlands.Global Langlands.Covering.CentralCover Langlands.QuotientIntegration
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions GeneralLinearGroupPoints
attribute [local instance] trivialCoefficientAction

private theorem test_on_product {K : Type} [Field K] [NumberField K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffine G.X.left]
    {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    [SecondCountableTopology E] (π : E →* AdelicGroupPoints K G)
    (Γ : Subgroup E) [LocallyCompactSpace Γ] [SecondCountableTopology Γ]
    (p : Γ →* InfiniteAdelicGroupPoints K G)
    (hp : ∀ (y : E) (x : InfiniteAdelicGroupPoints K G), π y = AdelicGroupPoints.ofInfinite K G x →
      ∃ hy : y ∈ Γ, p ⟨y, hy⟩ = x)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V Γ]
    [LieGroup 𝓘(ℝ, V) ∞ Γ]
    (hd : ∀ f : Γ → ℂ, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ f →
      ∃ h : InfinitePlotSmoothFunctions K G, ∀ᶠ x in 𝓝 (1 : Γ), f x = h.val (p x))
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Γ] [BorelSpace Γ]
    (dg : Measure E) [dg.IsHaarMeasure] (m : Measure Γ) [m.IsHaarMeasure]
    (U L : Subgroup E) (hLU : L ≤ U) (hL : IsFiniteLevelSubgroup π L)
    (hK : IsCompact (L : Set E)) (j : Γ × L →* E) (hj : IsOpenEmbedding j)
    (hjv : ∀ a, j a = a.1.val * a.2.val)
    (f : Γ → ℂ) (hf : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ f) (hfc : HasCompactSupport f) :
    ∃ k : E → ℂ, IsCoverTestFunction π k ∧
      ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
        (u : E → W), (∀ (x : E) (l : U), u (x * l.val) = u x) →
        (∫ x, k x • u x ∂dg) = ∫ a, f a • u a.val ∂m := by
  have : CompactSpace L := isCompact_iff_compactSpace.mp hK
  have : SecondCountableTopology L := inferInstanceAs (SecondCountableTopology (L : Set E))
  obtain ⟨c, -, hext⟩ := openProductTest E Γ L j hj dg m
  obtain ⟨k, hk, hkc, hk₁, hk₀, hbi, hint⟩ := hext f hf.continuous hfc
  have hj₁ (a : Γ) : j (a, 1) = a.val := by rw [hjv]; exact mul_one _
  have hj₂ (l : L) : j (1, l) = l.val := by rw [hjv]; exact one_mul _
  refine ⟨k, ⟨⟨hk, ?_, L, hL, ?_⟩, hkc, L, hL, ?_⟩, ?_⟩
  · intro e
    have he : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ (fun x : Γ => k (e * x.val)) := by
      by_cases hm : e ∈ j.range
      · obtain ⟨a, rfl⟩ := hm
        have heq : (fun x : Γ => k (j a * x.val)) = fun x => c • f (a.1 * x) := by
          funext x
          rw [← hj₁ x, ← map_mul, hk₁]
          rfl
        rw [heq]
        have hc : ContDiff ℝ ∞ (fun z : ℂ => c • z) :=
          (c • ContinuousLinearMap.id ℝ ℂ).contDiff
        have ha : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (fun x : Γ => a.1 * x) :=
          contMDiff_const.mul contMDiff_id
        exact hc.contMDiff.comp (hf.comp ha)
      · have heq : (fun x : Γ => k (e * x.val)) = fun _ => 0 := by
          funext x
          have hx : x.val ∈ j.range := ⟨_, hj₁ x⟩
          exact hk₀ _ (by rwa [j.range.mul_mem_cancel_right hx])
        rw [heq]
        exact contMDiff_const
    obtain ⟨h, hh⟩ := hd _ he
    refine ⟨h, ?_⟩
    rw [Filter.Eventually, nhds_subtype, mem_comap] at hh
    obtain ⟨S, hS, hs⟩ := hh
    filter_upwards [show S ∈ 𝓝 (1 : E) from hS] with y hy x hyx
    obtain ⟨hym, hpx⟩ := hp y x hyx
    rw [← hpx]
    exact hs (a := ⟨y, hym⟩) hy
  · intro l hl e
    simpa only [hj₂] using (hbi e ⟨l, hl⟩).1
  · intro l hl e
    simpa only [hj₂] using (hbi e ⟨l, hl⟩).2
  · intro W _ _ _ u hu
    have hv (a : Γ) (l : L) : u (j (a, l)) = u (j (a, 1)) := by
      rw [hj₁, hjv]
      exact hu a.val ⟨l.val, hLU l.property⟩
    simpa only [hj₁] using hint W u hv

open private lift_mem_iff from Langlands.Covering.KazhdanPatterson.KPPureArchimedeanCoverProof

/-- Extend each smooth test at infinity after shrinking the finite level. -/
theorem kpArchimedeanTestExtension : KPArchimedeanTestExtensionStatement := by
  intro K _ _ n r _ A _ _ D _ _ hOpen hπ
  let := D.adelicTopology
  have := D.adelic_isTopologicalGroup hOpen
  let Γ := kpPureArchimedeanSubgroup D
  let G := kpLinearScheme K r
  have hG := isConnectedReductive_generalLinear K (Fin r)
  have : LocallyOfFiniteType G.X.hom := by
    have := hG.smooth
    infer_instance
  have hP := isFiniteCentralCovering_kpCoverProjection D hOpen hπ
  have := hP.t2Space
  have := hP.secondCountableTopology
  obtain ⟨hq, ht, hs, -, -⟩ := kpPureArchimedeanCover K n r A D hOpen hπ
  have : LocallyCompactSpace (InfiniteAdelicGL K r) :=
    (infiniteAdelicGLRealReductive K r).locallyCompactSpace
  have : LocallyCompactSpace Γ := hq.locallyCompactSpace
  let e := infiniteHomeomorph K r
  let p : Γ →* InfiniteAdelicGroupPoints K G :=
    e.symm.toMulEquiv.toMonoidHom.comp (kpPureArchimedeanProjection D)
  have hp : IsLocalHomeomorph p :=
    e.symm.toHomeomorph.isLocalHomeomorph.comp hq.isLocalHomeomorph
  have hm (y : D.cocycle.Extension) (x : InfiniteAdelicGroupPoints K G)
      (hy : kpCoverProjection D y = AdelicGroupPoints.ofInfinite K G x) :
      ∃ h : y ∈ Γ, p ⟨y, h⟩ = x := by
    have hy' : kpNumberFieldAdelicProjection D y = AdelicGL.ofInfinite K r (e x) := by
      rw [← adelicHomeomorph_ofInfinite, ← hy]
      exact ((adelicEquiv K r).apply_symm_apply _).symm
    obtain ⟨h, hh⟩ := lift_mem_iff D y (e x) hy'
    refine ⟨h, ?_⟩
    change e.symm (kpPureArchimedeanProjection D ⟨y, h⟩) = x
    rw [hh, e.symm_apply_apply]
  obtain ⟨V, v₁, v₂, v₃, v₄, hlie, hd⟩ := infiniteCoverPlot K G _ hG.smoothDimension_spec Γ p hp
  refine ⟨V, v₁, v₂, v₃, v₄, hlie, ?_⟩
  intro _ _ _ _ dg _ m _ U hU
  obtain ⟨L, hLU, hk, hL, j, hj, hjv⟩ := kpArchimedeanOpenProduct K n r A D hOpen hπ U hU
  exact test_on_product (kpCoverProjection D) Γ p hm hd dg m U L hLU hL hk j hj hjv

end Langlands.KazhdanPatterson
